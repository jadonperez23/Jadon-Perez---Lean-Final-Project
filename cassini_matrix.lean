import Mathlib.Data.Int.Basic
import Library.Basic

/-!
# Cassini's Identity via the Fibonacci Matrix

We prove: F(n) * F(n+2) - F(n+1)^2 = (-1)^(n+1)

using the matrix M = [1,1],[1,0]], whose powers encode Fibonacci numbers.
Cassini falls out from det(M^n) = (-1)^n.
-/

-- Section 1: 2×2 integer matrices

structure Mat2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Mat2.mul (A B : Mat2) : Mat2 :=
  { a := A.a * B.a + A.b * B.c
    b := A.a * B.b + A.b * B.d
    c := A.c * B.a + A.d * B.c
    d := A.c * B.b + A.d * B.d }

def Mat2.one : Mat2 := { a := 1, b := 0, c := 0, d := 1 }

def Mat2.pow (A : Mat2) : ℕ → Mat2
  | 0     => Mat2.one
  | n + 1 => Mat2.mul (Mat2.pow A n) A

def M : Mat2 := { a := 1, b := 1, c := 1, d := 0 }


-- Section 2: Determinant and multiplicativity
def Mat2.det (A : Mat2) : ℤ := A.a * A.d - A.b * A.c

lemma det_mul (A B : Mat2) :
    Mat2.det (Mat2.mul A B) = Mat2.det A * Mat2.det B := by
  show (A.a * B.a + A.b * B.c) * (A.c * B.b + A.d * B.d) -
       (A.a * B.b + A.b * B.d) * (A.c * B.a + A.d * B.c) =
       (A.a * A.d - A.b * A.c) * (B.a * B.d - B.b * B.c)
  ring

lemma det_M : Mat2.det M = -1 := by
  show (1 : ℤ) * 0 - 1 * 1 = -1
  ring

-- Section 3: det(M^n) = (-1)^n
lemma det_pow (n : ℕ) : Mat2.det (Mat2.pow M n) = (-1) ^ n := by
  induction n with
  | zero =>
    show (1 : ℤ) * 1 - 0 * 0 = (-1) ^ 0
    ring
  | succ n ih =>
    unfold Mat2.pow
    rw [det_mul, ih, det_M, pow_succ]
    ring


-- Section 4: Structure of M^(n+1)
lemma pow_succ_a (n : ℕ) :
    (Mat2.pow M (n + 1)).a = (Mat2.pow M n).a + (Mat2.pow M n).b := by
  show (Mat2.pow M n).a * 1 + (Mat2.pow M n).b * 1 = (Mat2.pow M n).a + (Mat2.pow M n).b
  ring

lemma pow_succ_b (n : ℕ) :
    (Mat2.pow M (n + 1)).b = (Mat2.pow M n).a := by
  show (Mat2.pow M n).a * 1 + (Mat2.pow M n).b * 0 = (Mat2.pow M n).a
  ring

lemma pow_succ_c (n : ℕ) :
    (Mat2.pow M (n + 1)).c = (Mat2.pow M n).c + (Mat2.pow M n).d := by
  show (Mat2.pow M n).c * 1 + (Mat2.pow M n).d * 1 = (Mat2.pow M n).c + (Mat2.pow M n).d
  ring

lemma pow_succ_d (n : ℕ) :
    (Mat2.pow M (n + 1)).d = (Mat2.pow M n).c := by
  show (Mat2.pow M n).c * 1 + (Mat2.pow M n).d * 0 = (Mat2.pow M n).c
  ring

-- Section 5: Cassini's Identity
lemma pow_struct (n : ℕ) :
    (Mat2.pow M n).b = (Mat2.pow M n).c ∧
    (Mat2.pow M n).a = (Mat2.pow M n).c + (Mat2.pow M n).d := by
  induction n with
  | zero =>
    constructor
    · rfl
    · show (1 : ℤ) = 0 + 1; ring
  | succ n ih =>
    obtain ⟨ih_bc, ih_acd⟩ := ih
    constructor
    · rw [pow_succ_b, pow_succ_c]; exact ih_acd
    · rw [pow_succ_a, pow_succ_c, pow_succ_d, ih_acd, ih_bc]

def fib (n : ℕ) : ℤ := (Mat2.pow M n).c

/-- **Cassini's Identity**: F(n) * F(n+2) - F(n+1)^2 = (-1)^(n+1) -/
theorem cassini (n : ℕ) :
    fib n * fib (n + 2) - fib (n + 1) ^ 2 = (-1) ^ (n + 1) := by
  unfold fib
  obtain ⟨hbc, hacd⟩ := pow_struct n
  have h1 : (Mat2.pow M (n + 1)).c = (Mat2.pow M n).c + (Mat2.pow M n).d := pow_succ_c n
  have h2 : (Mat2.pow M (n + 1)).d = (Mat2.pow M n).c := pow_succ_d n
  have h3 : (Mat2.pow M (n + 2)).c = (Mat2.pow M (n + 1)).c + (Mat2.pow M (n + 1)).d :=
    pow_succ_c (n + 1)
  have hdet : Mat2.det (Mat2.pow M n) =
      (Mat2.pow M n).a * (Mat2.pow M n).d - (Mat2.pow M n).b * (Mat2.pow M n).c := rfl
  have final : (Mat2.pow M n).c * (Mat2.pow M (n + 2)).c -
      (Mat2.pow M (n + 1)).c ^ 2 = -Mat2.det (Mat2.pow M n) := by
    rw [h3, h1, h2, hdet, hacd, hbc]
    ring
  rw [final, det_pow]
  ring
