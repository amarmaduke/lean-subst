import Examples.SystemFOmega.Typing
open LeanSubst

namespace SystemFOmega

def infer (Δ : List Kind) : Ty -> Option Kind
| t#x => Δ[x]?
| λ[A] t => do
  let B <- infer (A::Δ) t
  A -:> B
| f `• a => do
  let A1 -:> B <- infer Δ f | none
  let A2 <- infer Δ a
  if A1 = A2 then B else none
| A -:> B => do
  let ★ <- infer Δ A | none
  let ★ <- infer Δ B | none
  ★
| ∀[K] P => do
  let ★ <- infer (K::Δ) P | none
  ★

theorem infer_sound {Δ K} : {A : Ty} -> infer Δ A = some K -> Δ ⊢ A : K
| t#x, e => .var e
| λ[A] t, e =>
  have ⟨K', e1, e2⟩ := Option.bind_eq_some_iff.1 e
  have e3 : K = A -:> K' := by injection e2; simp [*]
  .lam (infer_sound e1) %simp [e3]
| f `• a, e => sorry
| A -:> B, e => sorry
| ∀[K] P, e => sorry

theorem infer_complete {Δ A K} : Δ ⊢ A : K -> infer Δ A = some K
| .var j => j
| .lam j => by simp [infer, infer_complete j]
| .app j1 j2 => by simp [infer, infer_complete j1, infer_complete j2]
| .all j => by simp [infer, infer_complete j]
| .arrow j1 j2 => by simp [infer, infer_complete j1, infer_complete j2]

end SystemFOmega
