import Examples.CC.Typing
open LeanSubst

namespace CC

def SemSet := List Term -> Term -> Term -> Prop
def SemRel := List Term -> Term -> Term -> Term -> Prop

def Kripke (S : SemSet) : SemSet
| Γ, t, A => ∀ {Δ r}, Γ -⟨r⟩> Δ -> S Δ t⟨r⟩ A⟨r⟩

mutual
  inductive SnNor : SemSet -> SemSet
  | ax {S Γ} : SnNor S Γ ★ □
  | lam {S1 S2 S3 Γ A B t} {u : Univ} :
    Kripke S1 Γ (λ[A] t) (Π[A] B) ->
    SnNor S2 Γ A u ->
    SnNor S3 (A::Γ) t B ->
    SnNor S1 Γ (λ[A] t) (Π[A] B)
  | pi {S1 S2 S3 Γ A B} {u1 u2 : Univ} :
    Kripke S1 Γ (Π[A] B) u2 ->
    SnNor S2 Γ A u1 ->
    SnNor S3 (A::Γ) B u2 ->
    SnNor S1 Γ (Π[A] B) u2
  | neu {S Γ A t} : SnNeu S Γ t A -> SnNor S Γ t A
  | red {S Γ A t t'} :
    SnRed S Γ t t' A ->
    SnNor S Γ t' A ->
    SnNor S Γ t A

  inductive SnNeu : SemSet -> SemSet
  | var {S Γ A x} {u : Univ} :
    Γ.dget? x = some A ->
    SnNor S Γ A u ->
    SnNeu S Γ (#[u] x) A
  | app {S1 S2 S3 Γ A B B' f a} :
    SnNeu S1 Γ f (Π[A] B) ->
    SnNor S2 Γ a A ->
    B' = B[su a .: 𝐬0] ->
    SnNeu S3 Γ (f `• a) B'

  inductive SnRed : SemSet -> SemRel
  | beta {S1 S2 S3 Γ A B b t} {u : Univ} :
    SnNor S1 Γ A u ->
    SnNor S2 Γ t A ->
    SnRed S3 Γ ((λ[A] b) `• t) b[su t .: 𝐬0] B
  | step_app {S1 S2 Γ A B B' f f' a} :
    SnRed S1 Γ f f' (Π[A] B) ->
    B' = B[su a .: 𝐬0] ->
    SnRed S2 Γ (f `• a) (f' `• a) B'
end

structure KindCtx (Γ : List Term) where
  wf : ∀ {i T}, Γ.dget? i = some T -> Γ ⊢ T : □

mutual
  theorem SnNor.consistency {S Γ T t x} (e1 : KindCtx Γ) (e2 : T = #[.k] x) (h : Γ ⊢ T : ★) : ¬ SnNor S Γ t T
  | .lam j1 j2 j3 => by injection e2
  | .neu j => j.consistency e1 h
  | .red j1 j2 => SnNor.consistency e1 e2 h j2

  theorem SnNeu.consistency {S Γ T t} (e : KindCtx Γ) (h : Γ ⊢ T : ★) : ¬ SnNeu S Γ t T
  | .var j1 j2 =>
    have j1' := e.wf j1
    sorry
  | .app j1 j2 e2 => j1.consistency e sorry
end

theorem SnNor.consistency_all {S Γ T t} (e1 : ∀ (i : Nat), Γ[i]? = some ★) (e2 : T = Π[★] #[.k] 0)
  : ¬ SnNor S Γ t T
-- | .tlam j1 j2 => j2.consistency (x := 0) (by simp [e1]) (by injection e2)
| .lam j1 j2 j3 => j3.consistency (x := 0) (u := .t) sorry sorry
-- | .pi j1 j2 j3 => sorry
| .neu j => j.consistency e1
| .red j1 j2 => sorry --j2.consistency_all e1 e2

-- theorem Typing.consistency {t} : ¬ ([] ⊢ t : `∀ t#0) :=
--   have ξ : Nat -> SemSet := λ _ _ _ _ => False
--   λ j => SnNor.consistency_all rfl rfl (j.fundamental (.id ξ))




end CC
