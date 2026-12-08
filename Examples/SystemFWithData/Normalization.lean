
import LeanSubst
import Examples.SystemFWithData.Typing
import Examples.SystemFWithData.Model

open LeanSubst

namespace SystemFWithData

def SemSet := List Ty -> Ty -> Term -> Prop
def SemRel := List Ty -> Ty -> Term -> Term -> Prop

def Kripke (S : SemSet) : SemSet
| Γ, A, t => ∀ {r1 r2 Δ}, Γ -⟨r1, r2⟩> Δ -> S Δ A⟨r2⟩ t⟨r1, r2⟩

mutual
  inductive SnNor : SemSet -> SemSet
  | lam {S1 S2 Γ A B t} :
    Kripke S1 Γ (A -:> B) (λ[A] t) ->
    SnNor S2 (A::Γ) B t ->
    SnNor S1 Γ (A -:> B) (λ[A] t)
  | tlam {S1 S2 Γ P t} :
    Kripke S1 Γ (`∀ P) (Λ t) ->
    SnNor S2 Γ⟨.add Ty 1⟩ P t ->
    SnNor S1 Γ (`∀ P) (Λ t)
  | neu {S Γ A t} : SnNeu S Γ A t -> SnNor S Γ A t
  | red {S Γ A t t'} :
    SnRed S Γ A t t' ->
    SnNor S Γ A t' ->
    SnNor S Γ A t

  inductive SnNeu : SemSet -> SemSet
  | var {S Γ A x} :
    Γ[x]? = some A ->
    SnNeu S Γ A #x
  | app {S1 S2 S3 Γ A B f a} :
    SnNeu S1 Γ (A -:> B) f ->
    SnNor S2 Γ A a ->
    SnNeu S3 Γ B (f `• a)
  | tapp {S1 S2 Γ P P' f A} :
    SnNeu S1 Γ (`∀ P) f ->
    P' = P[su A .: 𝐬0] ->
    SnNeu S2 Γ P' (f •[A])

  inductive SnRed : SemSet -> SemRel
  | beta {S1 S2 Γ A B b t} :
    SnNor S1 Γ A t ->
    SnRed S2 Γ B ((λ[A] b) `• t) b[su t .: 𝐬0, .id Ty]
  | tbeta {S Γ P b t} :
    SnRed S Γ P ((Λ b) •[t]) b[.id Term, su t .: 𝐬0]
  | step_app {S1 S2 Γ A B f a f'} :
    SnRed S1 Γ (A -:> B) f f' ->
    SnRed S2 Γ B (f `• a) (f' `• a)
  | step_tapp {S1 S2 Γ P P' f A f'} :
    SnRed S1 Γ (`∀ P) f f' ->
    P' = P[su A .: 𝐬0] ->
    SnRed S2 Γ P' (f •[A]) (f' •[A])
end

mutual
  theorem SnNor.rename {S Γ Δ A t r1 r2} (m : Γ -⟨r1, r2⟩> Δ)
    : SnNor S Γ A t -> SnNor S Δ A⟨r2⟩ t⟨r1, r2⟩
  | .lam j1 j2 => .lam (λ m' => j1 (m.comp m') %simp) (j2.rename $ m.lift [_])
  | .tlam j1 j2 => .tlam (λ m' => j1 (m.comp m') %simp) (j2.rename $ m.lift_ty 1)
  | .neu j => .neu $ j.rename m
  | .red j1 j2 => .red (j1.rename m) (j2.rename m)

  theorem SnNeu.rename {S Γ Δ A t r1 r2} (m : Γ -⟨r1, r2⟩> Δ)
    : SnNeu S Γ A t -> SnNeu S Δ A⟨r2⟩ t⟨r1, r2⟩
  | .var h => .var (m.act h)
  | .app j1 j2 => .app (j1.rename m) (j2.rename m)
  | .tapp j e => .tapp (j.rename m) (by simp [e])

  theorem SnRed.rename {S Γ Δ A t t' r1 r2} (m : Γ -⟨r1, r2⟩> Δ)
    : SnRed S Γ A t t' -> SnRed S Δ A⟨r2⟩ t⟨r1, r2⟩ t'⟨r1, r2⟩
  := sorry
end

@[simp]
instance : Model SemSet where
  Arrow A B := fun
    | Γ, A' -:> B', λ[_] t =>
      ∀ (a : Action Term), SnNor A Γ A' a -> SnNor B Γ B' t[a .: 𝐬0, .id Ty]
    | _, _, _ => False
  All P := fun
    | Γ, `∀ P', Λ t =>
      ∀ (A : SemSet) (a : Action Ty), SnNor (P A) Γ P'[a .: .id Ty] t[.id Term, a .: 𝐬0]
    | _, _, _ => False

structure SemSubst (Γ Δ : List Ty) (ξ : Nat -> SemSet) (σ : Subst Term) (τ : Subst Ty) where
  act : ∀ {i} {T : Ty}, Γ[i]? = some T -> SnNor (⟦T⟧ ξ) Δ T[τ] (σ.act i)

notation:35 Γ:35 " -⟦" σ "," τ ";" ξ "⟧> " Δ:35 => SemSubst Γ Δ ξ σ τ

@[simp]
def SemTyping (Γ : List Ty) (t : Term) (A : Ty) :=
  ∀ {σ τ ξ Δ}, Γ -⟦σ,τ;ξ⟧> Δ -> SnNor (⟦A⟧ ξ) Δ A[τ] t[σ, τ]

notation:60 Γ:60 " ⊨ " t:60 " : " A:60 => SemTyping Γ t A

theorem SemSubst.id {Γ} ξ : Γ -⟦.id Term, .id Ty ; ξ⟧> Γ := ⟨λ h => .neu $ .var $ h %simp⟩

theorem SemSubst.cons {Γ Δ ξ σ} {τ : Subst Ty} A (a : Action Term)
  (h : SnNor (⟦ A ⟧ ξ) Δ A[τ] a) (m : Γ -⟦σ,τ;ξ⟧> Δ)
  : (A::Γ) -⟦a .: σ, τ; ξ⟧> Δ
:= ⟨λ {i T} h =>
  match i with
  | 0 => by simp_all
  | i + 1 => m.act h⟩

-- TODO: cleanup
theorem SemSubst.cons_ty {Γ Δ σ τ ξ} A (a : Action Ty) (m : Γ -⟦σ,τ;ξ⟧> Δ)
  : Γ⟨.add Ty 1⟩ -⟦σ, a .: τ; A .: ξ⟧> Δ
:= ⟨λ {i T} h =>
  have h1 : Γ[i]? = some T⟨.sub Ty 1⟩ := by norm_subst [<-h]
  have ⟨h2, e⟩ := List.getElem_of_getElem? h
  have lem2 := m.act h1
  by {
    simp_all; subst e; simp_all
    rw [<-List.rmap_getElem (by simp at h2; exact h2), Model.weaken]
    exact lem2
  }⟩

theorem SemSubst.lift {Γ Δ σ τ ξ} (m : Γ -⟦σ,τ;ξ⟧> Δ) A : A::Γ -⟦σ.lift [Ty],τ;ξ⟧> A[τ]::Δ :=
  ⟨λ {i T} h =>
    match i with
    | 0 => .neu $ .var (by simp_all)
    | i + 1 => (m.act h).rename (.add Δ [A[τ]]) %simp⟩

-- TODO: cleanup
theorem SemSubst.lift_ty {Γ Δ σ τ ξ} d (m : Γ -⟦σ,τ;ξ⟧> Δ)
  : Γ⟨.add Ty 1⟩ -⟦σ >> ·⟨.id Term, .add Ty 1⟩, τ.lift; d .: ξ⟧> Δ⟨.add Ty 1⟩
:= ⟨λ {i T} h =>
  have h1 : Γ[i]? = some T⟨.sub Ty 1⟩ := by norm_subst [<-h]
  have ⟨h2, e⟩ := List.getElem_of_getElem? h
  have lem := m.act h1
  by
  subst e; simp_all
  have lem2 := SnNor.rename (.add_ty Δ 1) lem
  simp at lem2
  rw [<-List.rmap_getElem (by simp at h2; simp [*]), Model.weaken]
  exact lem2⟩

theorem SemSubst.rename {Γ Δ Ξ σ τ ξ r1 r2} (m1 : Γ -⟦σ, τ; ξ⟧> Δ) (m2 : Δ -⟨r1,r2⟩> Ξ)
  : Γ -⟦σ >> ·⟨r1, r2⟩, τ >> ·⟨r2⟩; ξ⟧> Ξ
:= ⟨λ {i T} h => (m1.act h).rename m2 %simp⟩

theorem SnNor.app {S Δ T A B A' B' ξ f a}
  (e1 : S = ⟦A -:> B⟧ ξ) (e2 : T = A' -:> B')
  (j : SnNor (⟦A⟧ ξ) Δ A' a)
  : SnNor S Δ T f -> SnNor (⟦B⟧ ξ) Δ B' (f `• a)
| .lam (A := C) (B := D) (t := t) j1 j2 =>
  have e3 : A' = C ∧ B' = D := by injection e2; simp [*]
  have j3' {a : Action Term} : SnNor (⟦A⟧ ξ) Δ A' a -> SnNor (⟦B⟧ ξ) Δ B' t[a .: .id Term, .id Ty] := by
    simp_all [Kripke, Model.Arrow]; exact (j1 (.id Δ) a %simp)
  .red (.beta (S1 := ⟦A⟧ ξ) $ j %simp [e3.1]) (j3' j)
| .neu j1 => .neu (.app (S1 := S) (j1 %simp [e2]) j)
| .red j1 j2 => sorry

-- TODO: cleanup tlam case
theorem SnNor.tapp {S Δ T P P' ξ f} (A A' : Ty)
  (e1 : S = ⟦`∀ P⟧ ξ) (e2 : T = `∀ P')
  : SnNor S Δ T f -> SnNor (⟦P[su A .: 𝐬0]⟧ ξ) Δ P'[su A' .: 𝐬0] (f •[A'])
| .tlam (P := Q) j1 j2 =>
  have lem := j1 (.id Δ)
  have e2 : P' = Q := by injection e2; simp [*]
  .red .tbeta (by {
    rw [e1] at lem; simp [Model.All] at lem; subst e2
    replace lem := lem (⟦A⟧ ξ) (su A')
    rw [<-Model.beta] at lem
    exact lem
  })
| .neu j => sorry
| .red j1 j2 => sorry

theorem Typing.fundamental {Γ t A} : Γ ⊢ t : A -> Γ ⊨ t : A
| var j, σ, ξ, Δ, τ, mσ => mσ.act j
| lam (A := A') (B := B) (t := t) j, σ, τ, ξ, Δ, m =>
  have lem : Kripke (⟦A' -:> B⟧ ξ) Δ (A' -:> B)[τ] (λ[A'] t)[σ, τ] := λ {r1 r2 Ξ} mr {C} c =>
    j.fundamental ((m.rename mr).cons A' C (c %simp)) %norm_subst %simp
  .lam lem (j.fundamental (m.lift A') %simp)
| app j1 j2, σ, τ, ξ, Δ, m => SnNor.app rfl rfl (j2.fundamental m) (j1.fundamental m)
| tlam (P := P) (t := t) j, σ, τ, ξ, Δ, m =>
  have lem : Kripke (⟦`∀ P⟧ ξ) Δ (`∀ P)[τ] (Λ t)[σ, τ] := λ {r1 r2 Ξ} mr {C} c =>
    j.fundamental ((m.rename mr).cons_ty C c) %norm_subst %simp
  .tlam lem (j.fundamental (m.lift_ty (ξ 0)) %simp)
| tapp (A := C) j e, σ, τ, ξ, Δ, m => SnNor.tapp C C[τ] rfl rfl (j.fundamental m) %simp [e]

mutual
  theorem SnNor.consistency {S Γ T t x} (e1 : Γ = []) (e2 : T = t#x) : ¬ SnNor S Γ T t
  | .lam j1 j2 => by injection e2
  | .neu j => j.consistency e1
  | .red j1 j2 => j2.consistency e1 e2

  theorem SnNeu.consistency {S Γ T t} (e : Γ = []) : ¬ SnNeu S Γ T t
  | .var j => by simp_all
  | .app j _ | .tapp j _ => j.consistency e
end

theorem SnNor.consistency_all {S Γ T t} (e1 : Γ = []) (e2 : T = `∀ t#0) : ¬ SnNor S Γ T t
| .tlam j1 j2 => j2.consistency (x := 0) (by simp [e1]) (by injection e2)
| .neu j => j.consistency e1
| .red j1 j2 => j2.consistency_all e1 e2

theorem Typing.consistency {t} : ¬ ([] ⊢ t : `∀ t#0) :=
  have ξ : Nat -> SemSet := λ _ _ _ _ => False
  λ j => SnNor.consistency_all rfl rfl (j.fundamental (.id ξ))

end SystemFWithData
