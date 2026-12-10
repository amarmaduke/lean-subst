import Examples.SystemFOmega.Typing
open LeanSubst

namespace SystemFOmega

universe u u1 u2 u3
variable {D : Sort u}

@[simp]
abbrev Kind.Fn (D : Sort u) : Kind -> Sort u
| ★ => D
| A -:> B => A.Fn D -> B.Fn D

@[simp]
def Kind.Fn.empty (d : D) : (K : Kind) -> K.Fn D
| ★ => d
| _ -:> B => λ _ => Fn.empty d B

class Model (D : Sort u) where
  Arrow : D -> D -> D
  All : (D -> D) -> D
  Empty : D

section
set_option quotPrecheck false in
set_option hygiene false in
local notation "⟦ " t " : " K " ⟧ " ξ:100 => Model.int_ty ξ t K

@[simp]
def Model.int_ty [Model D] (ξ : Nat -> (K : Kind) -> K.Fn D) : Ty -> (K : Kind) -> K.Fn D
| t#x, K => ξ x K
| f •[A] a, B => ⟦f : A -:> B⟧ ξ $ ⟦a : A⟧ ξ
| λ[A] t, Ak -:> Bk => sorry
| A -:> B, ★ => Arrow (⟦A : ★⟧ ξ) (⟦B : ★⟧ ξ)
| ∀[K] P, ★ => sorry
| _, K => Kind.Fn.empty Empty K
end

notation "⟦ " t " : " K " ⟧ " ξ:100 => Model.int_ty ξ t K


end SystemFOmega
