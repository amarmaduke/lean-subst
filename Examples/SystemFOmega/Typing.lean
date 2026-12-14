import Examples.SystemFOmega.Term
import Examples.SystemFOmega.Reduction
open LeanSubst

namespace SystemFOmega

section
set_option quotPrecheck false in
set_option hygiene false in
local notation:60 Γ:60 " ⊢k " t:60 " : " A:60 => Kinding Γ t A

inductive Kinding : List Kind -> Ty -> Kind -> Prop where
| var {Δ K x} :
  Δ[x]? = some K ->
  Δ ⊢k t#x : K
| lam {Δ A B t} :
  A::Δ ⊢k t : B ->
  Δ ⊢k λ[A] t : A -:> B
| app {Δ A B f a} :
  Δ ⊢k f : A -:> B ->
  Δ ⊢k a : A ->
  Δ ⊢k f •[A] a : B
| all {Δ K P} :
  K::Δ ⊢k P : ★ ->
  Δ ⊢k ∀[K] P : ★
| arrow {Δ A B} :
  Δ ⊢k A : ★ ->
  Δ ⊢k B : ★ ->
  Δ ⊢k A -:> B : ★
end

notation:60 Γ:60 " ⊢k " t:60 " : " A:60 => Kinding Γ t A

section
set_option quotPrecheck false in
set_option hygiene false in
local notation:60 Δ:60 "&" Γ:60 " ⊢ " t:60 " : " A:60 => Typing Δ Γ t A

inductive Typing : List Kind -> List Ty -> Term -> Ty -> Prop where
| var {Δ Γ T x} :
  Γ[x]? = some T ->
  Δ ⊢k T : ★ ->
  Δ & Γ ⊢ #x : T
| lam {Δ Γ A B t} :
  Δ ⊢k A : ★ ->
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
  Δ ⊢k a : K ->
  P' = P[su a .: 𝐬0] ->
  Δ & Γ ⊢ f •[a] : P'
| conv {Δ Γ K A B t} :
  Δ & Γ ⊢ t : A ->
  A =β= B ->
  Δ ⊢k B : K ->
  Δ & Γ ⊢ t : B
end

notation:60 Δ:60 "&" Γ:60 " ⊢ " t:60 " : " A:60 => Typing Δ Γ t A

structure TypingRen (r1 : Ren Ty) (r2 : Ren Term) (Δ1 Δ2 : List Kind) (Γ1 Γ2 : List Ty) where
  act_ty : ∀ {x T}, Δ1[x]? = some T -> Δ2[r1.act x]? = some T
  act : ∀ {x T}, Γ1[x]? = some T -> Γ2[r2.act x]? = some T⟨r1⟩

notation:62 "(" Δ1 "; " Γ1 ")" " -⟨" r1 ", " r2 "⟩> "  "(" Δ2:62 "; " Γ2:62 ")" =>
  TypingRen r1 r2 Δ1 Δ2 Γ1 Γ2

theorem TypingRen.id Δ Γ : (Δ; Γ) -⟨.id Ty, .id Term⟩> (Δ; Γ) := ⟨λ h => h, λ h => h %simp⟩

theorem TypingRen.comp {Δ1 Δ2 Δ3 Γ1 Γ2 Γ3 r1 r2 k1 k2}
  (m1 : (Δ1; Γ1) -⟨r1, r2⟩> (Δ2; Γ2)) (m2 : (Δ2; Γ2) -⟨k1, k2⟩> (Δ3; Γ3))
  : (Δ1; Γ1) -⟨r1 >> k1, r2 >> k2⟩> (Δ3; Γ3)
:= ⟨λ h => m2.act_ty (m1.act_ty h), λ h => m2.act (m1.act h) %simp⟩

theorem TypingRen.cons {Δ1 Δ2 Γ1 Γ2 r1 r2 a A}
  (m : (Δ1; Γ1) -⟨r1, r2⟩> (Δ2; Γ2)) (h : Γ2[a]? = some A⟨r1⟩)
  : (Δ1; A::Γ1) -⟨r1, a .: r2⟩> (Δ2; Γ2)
:= ⟨m.act_ty, λ {x T} h =>
  match x with
  | 0 => by simp_all
  | _ + 1 => m.act h⟩

end SystemFOmega
