import Examples.SystemFOmega.Typing
import Examples.SystemFOmega.Kinding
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
  All : (((K : Kind) -> K.Fn D) -> D) -> D

section
set_option quotPrecheck false in
set_option hygiene false in
local notation "⟦ " Δ " ⊢m " t " : " K " ⟧ " ξ:100 => Model.int_ty Δ ξ t K

@[simp]
def Model.int_ty [Inhabited D] [Model D] (Δ : List Kind) (ξ : Nat -> (K : Kind) -> K.Fn D)
  : Ty -> (K : Kind) -> K.Fn D
| t#x, K => ξ x K
| f `• a, B =>
  match infer Δ a with
  | some A => ⟦Δ ⊢m f : A -:> B⟧ ξ $ ⟦Δ ⊢m a : A⟧ ξ
  | none => Kind.Fn.default B
| λ[_] t, A -:> B => λ a => ⟦A::Δ ⊢m t : B⟧ (Kind.point a .: ξ)
| A -:> B, ★ => Arrow (⟦Δ ⊢m A : ★⟧ ξ) (⟦Δ ⊢m B : ★⟧ ξ)
| ∀[K] P, ★ => All (λ d => ⟦K::Δ ⊢m P : ★⟧ (d .: ξ))
| _, K => Kind.Fn.default K
end

notation "⟦ " Δ " ⊢m " t " : " K " ⟧ " ξ:100 => Model.int_ty Δ ξ t K

@[simp]
def Model.int_subst [Inhabited D] [Model D]
  (Δ : List Kind) (ξ : Nat -> (K : Kind) -> K.Fn D) (σ : Subst Ty)
  : Nat -> (K : Kind) -> K.Fn D
| i, K => ⟦Δ ⊢m σ.act i : K⟧ ξ

notation "⟦ " Δ " ⊢m " σ " ⟧ " ξ:100 => Model.int_subst Δ ξ σ

theorem Model.rename [Inhabited D] [Model D]
  {Δ1 Δ2 r} {ξ : Nat -> (K : Kind) -> K.Fn D} (m : Δ1 -⟨r⟩> Δ2)
  : ∀ {A K}, ⟦ Δ2 ⊢m A⟨r⟩ : K ⟧ ξ = ⟦ Δ1 ⊢m A : K ⟧ (ξ ∘ r.act)
| t#x, K => by simp
| λ[_] t, A -:> B => by simp; sorry
| λ[_] _, ★ => rfl
| f `• a, B => by simp; sorry
| A -:> B, ★ => by simp [rename (A := A) m, rename (A := B) m]
| _ -:> _, _ -:> _ => rfl
| ∀[K] P, ★ => sorry
| ∀[_] P, _ -:> _ => rfl

@[simp]
theorem Model.weaken [Inhabited D] [Model D]
  {A : Ty} {K} {ξ : Nat -> (K : Kind) -> K.Fn D} (d : (K : Kind) → Kind.Fn D K)
  : ⟦ K'::Δ ⊢m A⟨.add Ty 1⟩ : K ⟧ (d .: ξ) = ⟦ Δ ⊢m A : K ⟧ ξ
:= rename (.succ Δ K')

theorem Model.subst [Inhabited D] [Model D]
  {Δ1 Δ2 σ} {ξ : Nat -> (K : Kind) -> K.Fn D} (m : Δ1 -[σ]> Δ2)
  : ∀ {A K}, ⟦ Δ2 ⊢m A[σ] : K ⟧ ξ = ⟦ Δ1 ⊢m A : K ⟧ (⟦Δ2 ⊢m σ⟧ ξ)
| t#x, K => by simp
| λ[_] t, A -:> B => by simp; sorry
| λ[_] _, ★ => rfl
| f `• a, B => by simp; sorry
| A -:> B, ★ => by simp [subst (A := A) m, subst (A := B) m]
| _ -:> _, _ -:> _ => rfl
| ∀[K] P, ★ => sorry
| ∀[_] P, _ -:> _ => rfl

@[simp]
theorem Model.beta [Inhabited D] [Model D]
  {Δ} {A B : Ty} {K K'} {ξ : Nat -> (K : Kind) -> K.Fn D} (j : Δ ⊢ B : K')
  : ⟦ Δ ⊢m A[su B .: .id Ty] : K ⟧ ξ = ⟦ K'::Δ ⊢m A : K ⟧ ((⟦Δ ⊢m B : · ⟧ ξ) .: ξ)
:=
  have lem : ⟦ Δ ⊢m su B .: 𝐬0(Ty) ⟧ ξ = (⟦Δ ⊢m B : · ⟧ ξ) .: ξ := by
    funext; case _ i K =>
    cases i <;> simp
  subst (A := A) (K := K) (ξ := ξ) (.cons (a := su B) (.id Δ) j) %simp [lem]

theorem Model.conv [Inhabited D] [Model D] {Δ K A B} {ξ : Nat -> (K : Kind) -> K.Fn D}
  : Δ ⊢ A ≡ B : K -> ⟦Δ ⊢m A : K⟧ ξ = ⟦Δ ⊢m B : K⟧ ξ
| .refl j => rfl
| .sym j => by simp [conv j]
| .trans j1 j2 => by simp [conv j1, conv j2]
| .lam_congr j => by simp [conv j]
| .app_congr j1 j2 => sorry
| .all_congr j => by simp [conv j]
| .arrow_congr j1 j2 => by simp [conv j1, conv j2]
| .beta j1 j2 e => by simp [e]; sorry

end SystemFOmega
