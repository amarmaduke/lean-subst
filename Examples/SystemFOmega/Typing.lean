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
  Δ ⊢k f `• a : B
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
  A =t= B ->
  Δ ⊢k B : K ->
  Δ & Γ ⊢ t : B
end

notation:60 Δ:60 "&" Γ:60 " ⊢ " t:60 " : " A:60 => Typing Δ Γ t A

end SystemFOmega
