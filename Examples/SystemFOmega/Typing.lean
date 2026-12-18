import Examples.SystemFOmega.Term
import Examples.SystemFOmega.Reduction
open LeanSubst

namespace SystemFOmega

section
set_option quotPrecheck false
set_option hygiene false

local notation:59 Γ:59 " ⊢ " t:59 " : " A:59 => Kinding Γ t A
local notation:59 Γ:59 " ⊢ " t:59 " ≡ " s:59 " : " A:59 => TypingConv Γ t s A
local notation:60 Δ:60 "&" Γ:60 " ⊢ " t:60 " : " A:60 => Typing Δ Γ t A

inductive Kinding : List Kind -> Ty -> Kind -> Prop where
| var {Δ K x} :
  Δ[x]? = some K ->
  Δ ⊢ t#x : K
| lam {Δ A B t} :
  A::Δ ⊢ t : B ->
  Δ ⊢ λ[A] t : A -:> B
| app {Δ A B f a} :
  Δ ⊢ f : A -:> B ->
  Δ ⊢ a : A ->
  Δ ⊢ f `• a : B
| all {Δ K P} :
  K::Δ ⊢ P : ★ ->
  Δ ⊢ ∀[K] P : ★
| arrow {Δ A B} :
  Δ ⊢ A : ★ ->
  Δ ⊢ B : ★ ->
  Δ ⊢ A -:> B : ★

inductive TypingConv : List Kind -> Ty -> Ty -> Kind -> Prop where
| refl {Δ K A} :
  Δ ⊢ A : K ->
  Δ ⊢ A ≡ A : K
| sym {Δ A B K} :
  Δ ⊢ B ≡ A : K ->
  Δ ⊢ A ≡ B : K
| trans {Δ K A B C} :
  Δ ⊢ A ≡ B : K ->
  Δ ⊢ B ≡ C : K ->
  Δ ⊢ A ≡ C : K
| lam_congr {Δ A B t1 t2} :
  A::Δ ⊢ t1 ≡ t2 : B ->
  Δ ⊢ λ[A] t1 ≡ λ[A] t2 : A -:> B
| app_congr {Δ A B f1 f2 a1 a2} :
  Δ ⊢ f1 ≡ f2 : A -:> B ->
  Δ ⊢ a1 ≡ a2 : A ->
  Δ ⊢ f1 `• a1 ≡ f2 `• a2 : B
| all_congr {Δ K P1 P2} :
  K::Δ ⊢ P1 ≡ P2 : ★ ->
  Δ ⊢ ∀[K] P1 ≡ ∀[K] P2 : ★
| arrow_congr {Δ A1 A2 B1 B2} :
  Δ ⊢ A1 ≡ A2 : ★ ->
  Δ ⊢ B1 ≡ B2 : ★ ->
  Δ ⊢ A1 -:> B1 ≡ A2 -:> B2 : ★
| beta {Δ A B} {b a t : Ty} :
  A::Δ ⊢ b : B ->
  Δ ⊢ a : A ->
  t = b[su a .: 𝐬0] ->
  Δ ⊢ (λ[A] b) `• a ≡ t : B
-- | eta {Δ A B b t} :
--   A::Δ ⊢ b ≡ t⟨.add Ty 1⟩ `• t#0 : B ->
--   Δ ⊢ λ[A] b ≡ t : A -:> B

inductive Typing : List Kind -> List Ty -> Term -> Ty -> Prop where
| var {Δ Γ T x} :
  Γ[x]? = some T ->
  Δ ⊢ T : ★ ->
  Δ & Γ ⊢ #x : T
| lam {Δ Γ A B t} :
  Δ ⊢ A : ★ ->
  Δ & A::Γ ⊢ t : B ->
  Δ & Γ ⊢ λ[A] t : A -:> B
| app {Δ Γ A B f a} :
  Δ & Γ ⊢ f : A -:> B ->
  Δ & Γ ⊢ a : A ->
  Δ & Γ ⊢ f `• a : B
| tlam {Δ Γ K P t} :
  K::Δ & Γ⟨.add Ty 1⟩ ⊢ t : P ->
  Δ & Γ ⊢ Λ[K] t : ∀[K] P
| tapp {Δ Γ K P P' f a} :
  Δ & Γ ⊢ f : ∀[K] P ->
  Δ ⊢ a : K ->
  P' = P[su a .: 𝐬0] ->
  Δ & Γ ⊢ f •[a] : P'
| conv {Δ Γ A B t} :
  Δ & Γ ⊢ t : A ->
  Δ ⊢ A ≡ B : ★ ->
  Δ & Γ ⊢ t : B
end

notation:59 Γ:59 " ⊢ " t:59 " : " A:59 => Kinding Γ t A
notation:59 Γ:59 " ⊢ " t:59 " ≡ " s:59 " : " A:59 => TypingConv Γ t s A
notation:60 Δ:60 "&" Γ:60 " ⊢ " t:60 " : " A:60 => Typing Δ Γ t A

structure KindingRen (r : Ren Ty) (Δ1 Δ2 : List Kind) where
  act : ∀ {x T}, Δ1[x]? = some T -> Δ2[r.act x]? = some T

notation:62 Δ1:62 " -⟨" r "⟩> " Δ2:62 => KindingRen r Δ1 Δ2

theorem KindingRen.id Δ : Δ -⟨.id _⟩> Δ := sorry

theorem KindingRen.cons {Δ1 Δ2 K r} {x : Nat} (m : Δ1 -⟨r⟩> Δ2) (j : Δ2[x]? = some K)
  : K::Δ1 -⟨x .: r⟩> Δ2
:= ⟨λ {x T} h =>
  match x with
  | 0 => by simp_all
  | _ + 1 => m.act h⟩

theorem KindingRen.comp {Δ1 Δ2 Δ3 r1 r2} (m1 : Δ1 -⟨r1⟩> Δ2) (m2 : Δ2 -⟨r2⟩> Δ3)
  : Δ1 -⟨r1 >> r2⟩> Δ3
:= sorry

theorem KindingRen.succ Δ K : Δ -⟨.add _ 1⟩> K::Δ :=
  ⟨λ {i T} h =>
    match i with
    | 0 => by simp [h]
    | _ + 1 => by simp_all⟩

theorem KindingRen.add Δ : ∀ Ks, Δ -⟨.add _ Ks.length⟩> Ks ++ Δ
| [] => id _
| K::Ks => (add Δ Ks).comp $ succ (Ks ++ Δ) K %simp

theorem KindingRen.lift {Δ1 Δ2 r} (m : Δ1 -⟨r⟩> Δ2) K : K::Δ1 -⟨r.lift⟩> K::Δ2 := sorry

structure KindingSubst (σ : Subst Ty) (Δ1 Δ2 : List Kind) where
  act : ∀ {i K}, Δ1[i]? = some K -> Δ2 ⊢ σ.act i : K

notation:62 Δ1:62 " -[" σ "]> " Δ2:62 => KindingSubst σ Δ1 Δ2

theorem KindingSubst.id Δ : Δ -[.id _]> Δ := sorry

theorem KindingSubst.cons {Δ1 Δ2 σ K} {a : Action Ty} (m : Δ1 -[σ]> Δ2) (j : Δ2 ⊢ a : K)
  : K::Δ1 -[a .: σ]> Δ2
:= ⟨λ {x T} h =>
  match x with
  | 0 => by simp_all
  | _ + 1 => m.act h⟩

theorem KindingSubst.comp {Δ1 Δ2 Δ3 σ1 σ2} (m1 : Δ1 -[σ1]> Δ2) (m2 : Δ2 -[σ2]> Δ3)
  : Δ1 -[σ1 >> ·[σ2]]> Δ3
:= sorry

theorem KindingSubst.succ Δ K : Δ -[.add _ 1]> K::Δ :=
  ⟨λ {i T} h =>
    match i with
    | 0 => .var h
    | _ + 1 => by sorry⟩

theorem KindingSubst.add Δ : ∀ Ks, Δ -[.add _ Ks.length]> Ks ++ Δ
| [] => id _
| K::Ks => (add Δ Ks).comp (succ (Ks ++ Δ) K) %simp

theorem KindingSubst.lift {Δ1 Δ2 r} (m : Δ1 -⟨r⟩> Δ2) K : K::Δ1 -⟨r.lift⟩> K::Δ2 := sorry


structure TypingRen (r1 : Ren Ty) (r2 : Ren Term) (Δ1 Δ2 : List Kind) (Γ1 Γ2 : List Ty) where
  ty : KindingRen r1 Δ1 Δ2
  act : ∀ {x T}, Γ1[x]? = some T -> Γ2[r2.act x]? = some T⟨r1⟩

notation:62 "(" Δ1 "; " Γ1 ")" " -⟨" r1 ", " r2 "⟩> "  "(" Δ2:62 "; " Γ2:62 ")" =>
  TypingRen r1 r2 Δ1 Δ2 Γ1 Γ2

theorem TypingRen.id Δ Γ : (Δ; Γ) -⟨.id Ty, .id Term⟩> (Δ; Γ) := ⟨.id Δ, λ h => h %simp⟩

theorem TypingRen.comp {Δ1 Δ2 Δ3 Γ1 Γ2 Γ3 r1 r2 k1 k2}
  (m1 : (Δ1; Γ1) -⟨r1, r2⟩> (Δ2; Γ2)) (m2 : (Δ2; Γ2) -⟨k1, k2⟩> (Δ3; Γ3))
  : (Δ1; Γ1) -⟨r1 >> k1, r2 >> k2⟩> (Δ3; Γ3)
:= ⟨m1.ty.comp m2.ty, λ h => m2.act (m1.act h) %simp⟩

theorem TypingRen.cons {Δ1 Δ2 Γ1 Γ2 r1 r2 a A}
  (m : (Δ1; Γ1) -⟨r1, r2⟩> (Δ2; Γ2)) (h : Γ2[a]? = some A⟨r1⟩)
  : (Δ1; A::Γ1) -⟨r1, a .: r2⟩> (Δ2; Γ2)
:= ⟨m.ty, λ {x T} h =>
  match x with
  | 0 => by simp_all
  | _ + 1 => m.act h⟩

end SystemFOmega
