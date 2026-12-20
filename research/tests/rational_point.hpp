#pragma once
// Independent rational group law for the tests, with both coordinates.
struct RPoint {
  mpq_class x, y;
};
RPoint addR(const RPoint &a, const RPoint &b, const Quart &q) {
  mpq_class f;
  if (a.x == b.x) {
    assert(a.y == b.y && a.y != 0);
    f = (3 * a.x * a.x + 2 * (q.u + q.v) * a.x + mpz_class(q.u) * q.v) /
        (2 * a.y);
  } else
    f = (b.y - a.y) / (b.x - a.x);
  mpq_class x = f * f - q.u - q.v - a.x - b.x;
  return {x, f * (a.x - x) - a.y};
}
RPoint multiple(int m, const Quart &q) {
  RPoint T{q.b * q.c, mpz_class(q.b * q.c) * q.d};
  if (m == 1) return T;
  RPoint R = multiple(m / 2, q);
  R = addR(R, R, q);
  if (m & 1) R = addR(R, T, q);
  return R;
}
