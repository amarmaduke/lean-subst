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
def Kind.Fn.default [Inhabited D] : (K : Kind) -> K.Fn D
| ★ => Inhabited.default
| _ -:> B => λ _ => Fn.default B

instance [Inhabited D] : Inhabited ((K : Kind) -> K.Fn D) where
  default := Kind.Fn.default

def Kind.point [Inhabited D] {Q : Kind} (x : Q.Fn D) : (K : Kind) -> K.Fn D := λ K =>
  if e : Q = K then x %simp [e] else .default K

class Model (D : Sort u) [Inhabited D] where
  Arrow : D -> D -> D
  All : (K : Kind) -> (K.Fn D -> D) -> D

section
set_option quotPrecheck false in
set_option hygiene false in
local notation "⟦ " t " : " K " ⟧ " ξ:100 => Model.int_ty ξ t K

@[simp]
def Model.int_ty [Inhabited D] [Model D] (ξ : Nat -> (K : Kind) -> K.Fn D) : Ty -> (K : Kind) -> K.Fn D
| t#x, K => ξ x K
| f •[A] a, B => ⟦f : A -:> B⟧ ξ $ ⟦a : A⟧ ξ
| λ[_] t, A -:> B => λ F => ⟦t : B⟧ (A.point F .: ξ)
| A -:> B, ★ => Arrow (⟦A : ★⟧ ξ) (⟦B : ★⟧ ξ)
| ∀[K] P, ★ => All K (λ d => ⟦P : ★⟧ (K.point d .: ξ))
| _, K => Kind.Fn.default K
end

notation "⟦ " t " : " K " ⟧ " ξ:100 => Model.int_ty ξ t K

@[simp]
def Model.int_subst [Inhabited D] [Model D] (ξ : Nat -> (K : Kind) -> K.Fn D) (σ : Subst Ty)
  : Nat -> (K : Kind) -> K.Fn D
| i, K => ⟦σ.act i : K⟧ ξ

notation "⟦ " σ " ⟧ " ξ:100 => Model.int_subst ξ σ

theorem Model.rename [Inhabited D] [Model D] {K} {ξ : Nat -> (K : Kind) -> K.Fn D} (r : Ren Ty)
  : {A : Ty} -> ⟦ A⟨r⟩ : K ⟧ ξ = ⟦ A : K ⟧ (ξ ∘ r.act)
:= sorry

@[simp]
theorem Model.weaken [Inhabited D] [Model D]
  {A : Ty} {K} {ξ : Nat -> (K : Kind) -> K.Fn D} (d : (K : Kind) → Kind.Fn D K)
  : ⟦ A⟨.add Ty 1⟩ : K ⟧ (d .: ξ) = ⟦ A : K ⟧ ξ
:= rename (.add Ty 1)

theorem Model.subst [Inhabited D] [Model D] {K} {ξ : Nat -> (K : Kind) -> K.Fn D} (σ : Subst Ty)
  : {A : Ty} -> ⟦ A[σ] : K ⟧ ξ = ⟦ A : K ⟧ (⟦ σ ⟧ ξ)
:= sorry

@[simp]
theorem Model.beta [Inhabited D] [Model D] {A B : Ty} {K} {ξ : Nat -> (K : Kind) -> K.Fn D}
  : ⟦ A[su B .: .id Ty] : K ⟧ ξ = ⟦ A : K ⟧ (K.point (⟦ B : K ⟧ ξ) .: ξ)
:= by
  sorry
  -- rw [subst (su B .: .id Ty)]; congr
  -- funext; case _ i =>
  -- cases i <;> simp

end SystemFOmega
