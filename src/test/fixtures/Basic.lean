import Mathlib

/-!
# Scratch file

Define objects and prove theorems about them here.
-/

/-- A simple inductive type: unary natural numbers. -/
inductive Unary where
  | zero : Unary
  | succ : Unary → Unary
  deriving Repr, DecidableEq

namespace Unary

/-- Addition on `Unary`, by recursion on the second argument. -/
def add : Unary → Unary → Unary
  | m, .zero => m
  | m, .succ n => .succ (add m n)

instance : Add Unary := ⟨add⟩

@[simp] theorem add_zero (m : Unary) : m + zero = m := rfl

@[simp] theorem add_succ (m n : Unary) : m + succ n = succ (m + n) := rfl

@[simp] theorem zero_add (m : Unary) : zero + m = m := by
  induction m with
  | zero => rfl
  | succ n ih => simp [ih]

theorem add_assoc (a b c : Unary) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ n ih => simp [ih]

end Unary

/-- A structure, with a theorem about it. -/
structure Point where
  x : ℤ
  y : ℤ
  deriving Repr, DecidableEq

namespace Point

def add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩

instance : Add Point := ⟨add⟩

theorem add_comm (p q : Point) : p + q = q + p := by
  show Point.add p q = Point.add q p
  simp [Point.add, Int.add_comm]

end Point



def evens : Set Nat := {n | n % 2 = 0}
def small : Set Nat := {1, 2, 3}

example : 2 ∈ evens := by
  rfl

example : 2 ∈ small := by
  simp [small]
