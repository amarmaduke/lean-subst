import LeanSubst
open LeanSubst

@[simp]
def List.dget? {T} [RenMap T [T]] : List T -> Nat -> Option T
| [], _ => none
| x::_, 0 => x⟨.add T 1⟩
| _::xs, n + 1 => (xs.dget? n)⟨.add T 1⟩

@[simp]
theorem dget?_cons_succ {T} [RenMap T [T]] {Γ : List T} {A B x} (h : (A::Γ).dget? (x + 1) = some B)
  : ∃ B', Γ.dget? x = some B' ∧ B = B'⟨.add T 1⟩
:= by
  simp only [List.dget?] at h
  cases e : Γ.dget? x <;> simp_all
