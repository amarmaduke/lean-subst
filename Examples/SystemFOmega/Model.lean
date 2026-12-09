import Examples.SystemFOmega.Typing
open LeanSubst

namespace SystemFOmega

universe u u1 u2 u3
variable {D : Kind -> Sort u1}

class Model (D : Kind -> Sort u) where
  Arrow : D ★ -> D ★ -> D ★
  All : ((k : Kind) ×' D k -> D ★) -> D ★
  Lambda {A B} : D A -> D B -> D (A -:> B)

@[simp]
def Model.int_ty [Model D] (ξ : Nat -> (k : Kind) -> D k) : Ty -> (k : Kind) -> D k
| t#x => ξ x
| f `• a =>
  have f' := int_ty ξ f
  have a' := int_ty ξ a
  sorry
| λ[A] t => sorry
| A -:> B => sorry
| ∀[K] P => sorry


end SystemFOmega
