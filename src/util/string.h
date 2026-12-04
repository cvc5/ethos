/******************************************************************************
 * This file is part of the ethos project.
 *
 * Copyright (c) 2023-2024 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 ******************************************************************************/
#ifndef UTIL__STRING_H
#define UTIL__STRING_H

#include <iosfwd>
#include <string>
#include <vector>
#include <cstdint>

namespace ethos {

/** The cvc5 string class
 *
 * This data structure is the domain of values for the string type. It can also
 * be used as a generic utility for representing strings.
 */
class String
{
 public:
  /**
   * This is the cardinality of the alphabet that is representable by this
   * class, i.e. the code points of characters are 0, ..., num_codes()-1.
   *
   * By default, as per the SMT-LIB standard for strings, we support the first
   * 3 planes of Unicode characters, where 196608 = 3*16^4. This can be changed
   * via setMaxCodePoint.
   */
  static inline unsigned num_codes() { return s_maxCodePoint + 1; }
  /** The maximum code point, which is num_codes()-1. */
  static inline unsigned maxCodePoint() { return s_maxCodePoint; }
  /** The default maximum code point, as specified by SMT-LIB version 2.6. */
  static constexpr unsigned defaultMaxCodePoint() { return 0x2FFFF; }
  /**
   * The largest value that may be given to setMaxCodePoint, which is the
   * largest Unicode code point.
   */
  static constexpr unsigned maxMaxCodePoint() { return 0x10FFFF; }
  /**
   * The smallest value that may be given to setMaxCodePoint. All 7-bit ASCII
   * characters must be representable, since printable characters appear
   * unescaped in string literals.
   */
  static constexpr unsigned minMaxCodePoint() { return 0x7F; }
  /**
   * Set the maximum code point. This should be called before any strings are
   * constructed. Returns false and does nothing if m is not in the range
   * [minMaxCodePoint(), maxMaxCodePoint()].
   */
  static bool setMaxCodePoint(unsigned m);
  /** constructors for String
   *
   * Internally, a cvc5::internal::String is represented by a vector of unsigned
   * integers (d_str) representing the code points of the characters.
   *
   * To build a string from a C++ string, we may process escape sequences
   * according to the SMT-LIB standard. In particular, if useEscSequences is
   * true, we convert unicode escape sequences:
   *  \u d_3 d_2 d_1 d_0
   *  \u{d_0}
   *  \u{d_1 d_0}
   *  \u{d_2 d_1 d_0}
   *  \u{d_3 d_2 d_1 d_0}
   *  \u{d_4 d_3 d_2 d_1 d_0}
   * where d_0 ... d_4 are hexadecimal digits, to the appropriate character.
   * If the maximum code point requires more than 5 hexadecimal digits (e.g.
   * it is 0x10FFFF), then escape sequences in braces may also have that many
   * digits, e.g. \u{d_5 d_4 d_3 d_2 d_1 d_0}. An escape sequence whose value
   * is greater than the maximum code point is not treated as an escape
   * sequence, i.e. its characters are taken verbatim.
   *
   * If useEscSequences is false, then the characters of the constructed
   * cvc5::internal::String correspond one-to-one with the input string.
   */
  String() = default;
  explicit String(const std::string& s, bool useEscSequences = false)
      : d_str(toInternal(s, useEscSequences))
  {
  }
  explicit String(const std::vector<unsigned>& s);

  String& operator=(const String& y) {
    if (this != &y) {
      d_str = y.d_str;
    }
    return *this;
  }

  String concat(const String& other) const;

  bool operator==(const String& y) const { return cmp(y) == 0; }

  /* toString
   * Converts this string to a std::string.
   *
   * The unprintable characters are converted to unicode escape sequences as
   * described above.
   *
   * If useEscSequences is false, the string's printable characters are
   * printed as characters. Notice that for all std::string s having only
   * printable characters, we have that
   *    cvc5::internal::String( s ).toString() = s.
   */
  std::string toString(bool useEscSequences = false) const;
  /** is less than or equal to string y */
  bool isLeq(const String& y) const;
  /** Return the length of the string */
  std::size_t size() const { return d_str.size(); }

  /**
   * Return the first position y occurs in this string, or std::string::npos
   * otherwise.
   */
  std::size_t find(const String& y, const std::size_t start = 0) const;
  /**
   * Return the first position y occurs in this string searching from the end,
   * or std::string::npos otherwise.
   */
  std::size_t rfind(const String& y, const std::size_t start = 0) const;
  /** Replace the character at index i in this string with t */
  String update(std::size_t i, const String& t) const;
  /** Replace the first occurrence of s in this string with t */
  String replace(const String& s, const String& t) const;
  /** Return the substring of this string starting at index i with size at most
   * j */
  String substr(std::size_t i, std::size_t j) const;

  /**
   * Returns true if this string corresponds in text to a number, for example
   * this returns true for strings "7", "12", "004", "0" and false for strings
   * "abc", "4a", "-4", "".
   */
  bool isNumber() const;
  /** Get the unsigned representation (code points) of this string */
  const std::vector<unsigned>& getVec() const { return d_str; }
  /** is the unsigned a digit?
   *
   * This is true for code points between 48 ('0') and 57 ('9').
   */
  static bool isDigit(unsigned character);
  /** is the unsigned a hexadecimal digit?
   *
   * This is true for code points between 48 ('0') and 57 ('9'), code points
   * between 65 ('A') and 70 ('F) and code points between 97 ('a') and 102 ('f).
   */
  static bool isHexDigit(unsigned character);
  /** is the unsigned a printable code point?
   *
   * This is true for Unicode 32 (' ') to 126 ('~').
   */
  static bool isPrintable(unsigned character);

  /**
   * Returns the maximum length of string representable by this class.
   * Corresponds to the maximum size of d_str.
   */
  static size_t maxSize();
  /** Hash function */
  size_t hash() const
  {
    std::size_t seed = d_str.size();
    for(auto& i : d_str) {
      seed ^= i + 0x9e3779b9 + (seed << 6) + (seed >> 2);
    }
    return seed;
  }
 private:
  /**
   * Helper for toInternal: add character ch to vector vec, storing a string in
   * internal format. The character is stored as the code point of its value,
   * also if it is not printable, e.g. a tab or newline, which SMT-LIB permits
   * in string literals and quoted symbols. Dropping it would identify
   * distinct string literals, e.g. "a<TAB>b" and "ab", and distinct names of
   * variables.
   */
  static void addCharToInternal(unsigned char ch, std::vector<unsigned>& vec);
  /**
   * Convert the string s to the internal format (vector of code points).
   * The argument useEscSequences is whether to process unicode escape
   * sequences.
   */
  static std::vector<unsigned> toInternal(const std::string& s,
                                          bool useEscSequences);

  /**
   * Returns a negative number if *this < y, 0 if *this and y are equal and a
   * positive number if *this > y.
   */
  int cmp(const String& y) const;
  /**
   * The maximum number of hexadecimal digits in an escape sequence of the
   * form \u{...}, which is 5 or the number of digits of the maximum code
   * point, whichever is larger.
   */
  static size_t maxEscDigits();
  /** The maximum code point */
  static unsigned s_maxCodePoint;
  /** The data */
  std::vector<unsigned> d_str;
};

std::ostream& operator<<(std::ostream& os, const String& s);

struct StringHashFunction
{
  inline size_t operator()(const String& s) const { return s.hash(); }
};

}

#endif /* UTIL__STRING_H */
