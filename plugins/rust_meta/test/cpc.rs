use pathos_compiled_checker::*;

fn n(s: &mut Store, name: &str, args: &[Term]) -> Term {
    s.named(name, args).unwrap()
}
fn index(s: &mut Store, i: u32) -> Term {
    s.raw(Lit::Numeral(Integer::from(i))).unwrap()
}
fn list(s: &mut Store, nil: &str, cons: &str, ts: &[Term]) -> Term {
    let mut tail = n(s, nil, &[]);
    for &t in ts.iter().rev() {
        tail = n(s, cons, &[t, tail]);
    }
    tail
}

#[test]
fn arithmetic_normalization_of_a_real_constant_proves_a_refutation() {
    // (declare-const x Real)
    // (assume @p0 (not (= x x)))
    // (step @p1 (= x x) :rule arith_poly_norm :args ((= x x)))
    // (step @p2 false :rule contra :premises (@p1 @p0))
    let mut s = Store::default();
    let real = n(&mut s, "Real", &[]);
    let id = index(&mut s, 0);
    let x = n(&mut s, "$emb_UConst", &[id, real]);
    let eq = n(&mut s, "=", &[]);
    let eq_x = s.apply(eq, x).unwrap();
    let eq_xx = s.apply(eq_x, x).unwrap();
    let not = n(&mut s, "not", &[]);
    let denial = s.apply(not, eq_xx).unwrap();
    let assumptions = list(&mut s, "$emb_al.nil", "$emb_al.cons", &[denial]);
    let args = list(&mut s, "$emb_al.nil", "$emb_al.cons", &[eq_xx]);
    let empty_premises = n(&mut s, "$emb_indl.nil", &[]);
    let norm = n(&mut s, "$emb_r.arith_poly_norm", &[]);
    let step = n(&mut s, "$emb_cmd.step", &[norm, args, empty_premises]);
    let empty_args = n(&mut s, "$emb_al.nil", &[]);
    let zero = index(&mut s, 0);
    let one = index(&mut s, 1);
    let premises = list(&mut s, "$emb_indl.nil", "$emb_indl.cons", &[zero, one]);
    let contra = n(&mut s, "$emb_r.contra", &[]);
    let contradiction = n(&mut s, "$emb_cmd.step", &[contra, empty_args, premises]);
    let commands = list(
        &mut s,
        "$emb_cmdl.nil",
        "$emb_cmdl.cons",
        &[step, contradiction],
    );
    for caching in [true, false] {
        s.set_caching(caching);
        assert_eq!(s.check_refutation(assumptions, commands), Ok(true));
        assert_eq!(s.check_proof(assumptions, commands), Ok(Verdict::Correct));
    }
}

// The translation side conditions are compiled from Eunoia, see
// plugins/model_smt/translation_checks.eo; what a rule asks of its arguments
// is what their types say (`list` of an @List, `type` of a Type) or, for what
// no type says, what the CPC semantics says with `define-rule ... :args`.
fn translatable(s: &mut Store, rule: &str, args: &[Term]) -> bool {
    let r = n(s, rule, &[]);
    let args = list(s, "$emb_al.nil", "$emb_al.cons", args);
    let b = generated::eo__24eo_5ftranslatable_5frule_5fargs(s, r, args).unwrap();
    s.boolean_value(b, true).unwrap() == Some(true)
}

#[test]
fn rule_arguments_are_asked_what_the_semantics_says() {
    let mut s = Store::default();
    let real = n(&mut s, "Real", &[]);
    let reglan = n(&mut s, "RegLan", &[]);
    let zero = index(&mut s, 0);
    let one = index(&mut s, 1);
    let x = n(&mut s, "$emb_UConst", &[zero, real]);
    let r = n(&mut s, "$emb_UConst", &[one, reglan]);
    // A rule whose arguments are all a term asks that each have a translation,
    // whatever their number.
    assert!(translatable(&mut s, "$emb_r.contra", &[]));
    assert!(translatable(&mut s, "$emb_r.contra", &[x, r]));
    let bad = n(&mut s, "$emb_al.nil", &[]);
    assert!(!translatable(&mut s, "$emb_r.contra", &[x, bad]));
    // wf_elem: an element of a container, which a regular language cannot be.
    assert!(translatable(&mut s, "$emb_r.sets_choose_singleton", &[x]));
    assert!(!translatable(&mut s, "$emb_r.sets_choose_singleton", &[r]));
    // A rule with kinds takes exactly as many arguments as it has kinds.
    assert!(!translatable(&mut s, "$emb_r.sets_choose_singleton", &[]));
    assert!(!translatable(&mut s, "$emb_r.sets_choose_singleton", &[x, x]));
    // list, which an argument of type @List is: an EO list of terms that each
    // translate, and nothing else.
    let nil = n(&mut s, "$eo_List_nil", &[]);
    let cons = n(&mut s, "$eo_List_cons", &[]);
    let cx = s.apply(cons, x).unwrap();
    let xs = s.apply(cx, nil).unwrap();
    assert!(translatable(&mut s, "$emb_r.instantiate", &[nil]));
    assert!(translatable(&mut s, "$emb_r.instantiate", &[xs]));
    assert!(!translatable(&mut s, "$emb_r.instantiate", &[x]));
    let cb = s.apply(cons, bad).unwrap();
    let bads = s.apply(cb, nil).unwrap();
    assert!(!translatable(&mut s, "$emb_r.instantiate", &[bads]));
    // type, which an argument of type Type is: a type, translating to a
    // well-formed one; a term is not one.
    assert!(translatable(&mut s, "$emb_r.exists_string_length", &[real, x, x]));
    assert!(!translatable(&mut s, "$emb_r.exists_string_length", &[x, x, x]));
    // wf_term: a term of a well-formed type, which RegLan is at top level.
    assert!(translatable(&mut s, "$emb_r.distinct_binary_elim", &[x, x]));
    assert!(translatable(&mut s, "$emb_r.distinct_binary_elim", &[r, x]));
    assert!(!translatable(&mut s, "$emb_r.distinct_binary_elim", &[bad, x]));
}

// A walk over a list is a loop, not a recursion: its depth is not the list's
// length, so a long proof is not one that stops without a verdict. The depth
// here is far less than the length of each list.
#[test]
fn long_lists_are_walked_in_a_loop() {
    let mut s = Store::new(Limits {
        depth: 64,
        ..Limits::default()
    });
    let real = n(&mut s, "Real", &[]);
    let zero = index(&mut s, 0);
    let x = n(&mut s, "$emb_UConst", &[zero, real]);
    let bad = n(&mut s, "$emb_al.nil", &[]);
    let len = 5000;
    let mut xs = vec![x; len];
    let push = n(&mut s, "$emb_cmd.assume_push", &[x]);
    let mut pushes = vec![push; len];
    let nil = n(&mut s, "$eo_List_nil", &[]);
    let cons = n(&mut s, "$eo_List_cons", &[]);
    let eo_list = |s: &mut Store, ts: &[Term]| {
        let mut tail = nil;
        for &t in ts.iter().rev() {
            let ct = s.apply(cons, t).unwrap();
            tail = s.apply(ct, tail).unwrap();
        }
        tail
    };
    let truth = |s: &mut Store, b: Term| s.boolean_value(b, true).unwrap();
    for good in [true, false] {
        if !good {
            // one that does not translate, in the middle of each list
            xs[len / 2] = bad;
            pushes[len / 2] = n(&mut s, "$emb_cmd.assume_push", &[bad]);
        }
        let args = list(&mut s, "$emb_al.nil", "$emb_al.cons", &xs);
        let b = generated::eo__24eo_5ftranslatable_5fargs(&mut s, args).unwrap();
        assert_eq!(truth(&mut s, b), Some(good));
        let cmds = list(&mut s, "$emb_cmdl.nil", "$emb_cmdl.cons", &pushes);
        let b = generated::eo__24eo_5ftranslatable_5fcmd_5flist(&mut s, cmds).unwrap();
        assert_eq!(truth(&mut s, b), Some(good));
        let l = eo_list(&mut s, &xs);
        let b = generated::eo__24eo_5ftranslatable_5flist(&mut s, l).unwrap();
        assert_eq!(truth(&mut s, b), Some(good));
    }
}

#[test]
fn binaries_wider_than_the_limit_are_an_error() {
    // `$emb_Binary` cuts its value to its width, which takes time and space
    // in the width: a negative value at width 2^32 - 1 is about 134 million
    // limbs. A width past `Limits::bits` is refused first.
    let mut s = Store::default();
    let bits = Limits::default().bits;
    let minus_one = s.raw(Lit::Numeral(Integer::one().neg())).unwrap();
    for (w, ok) in [(bits, true), (bits + 1, false), (u64::from(u32::MAX), false), (1 << 40, false)] {
        let width = s.raw(Lit::Numeral(Integer::from(w))).unwrap();
        let r = s.named("$emb_Binary", &[width, minus_one]);
        assert_eq!(r.is_ok(), ok, "{w}: {r:?}");
        if !ok {
            assert_eq!(r, Err(CheckError::Limit), "{w}");
        }
    }
}
