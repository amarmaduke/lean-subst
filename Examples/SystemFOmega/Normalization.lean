import Examples.SystemFOmega.Typing
open LeanSubst

namespace SystemFOmega

def SemSet := List Kind -> List Ty -> Ty -> Term -> Prop
def SemRel := List Kind -> List Ty -> Ty -> Term -> Term -> Prop

def Kripke (S : SemSet) : SemSet
| Δ1, Γ1, A, t => ∀ {r1 r2 Δ2 Γ2}, (Δ1; Γ1) -⟨r1, r2⟩> (Δ2; Γ2) -> S Δ2 Γ2 A⟨r1⟩ t⟨r2, r1⟩

mutual
  inductive SnNor : SemSet -> SemSet
  | lam {S1 S2 Δ Γ A B t} :
    Kripke S1 Δ Γ (A -:> B) (λ[A] t) ->
    SnNor S2 Δ (A::Γ) B t ->
    SnNor S1 Δ Γ (A -:> B) (λ[A] t)
  | tlam {S1 S2 Δ Γ K P t} :
    Kripke S1 Δ Γ (∀[K] P) (Λ[K] t) ->
    SnNor S2 (K::Δ) Γ⟨.add Ty 1⟩ P t ->
    SnNor S1 Δ Γ (∀[K] P) (Λ[K] t)
  | neu {S Δ Γ A t} : SnNeu S Δ Γ A t -> SnNor S Δ Γ A t
  | red {S Δ Γ A t t'} :
    SnRed S Δ Γ A t t' ->
    SnNor S Δ Γ A t' ->
    SnNor S Δ Γ A t

  inductive SnNeu : SemSet -> SemSet
  | var {S Δ Γ A x} :
    Γ[x]? = some A ->
    SnNeu S Δ Γ A #x
  | app {S1 S2 S3 Δ Γ A B f a} :
    SnNeu S1 Δ Γ (A -:> B) f ->
    SnNor S2 Δ Γ A a ->
    SnNeu S3 Δ Γ B (f `• a)
  | tapp {S1 S2 Δ Γ K P P' f A} :
    SnNeu S1 Δ Γ (∀[K] P) f ->
    P' = P[su A .: 𝐬0] ->
    SnNeu S2 Δ Γ P' (f •[A])

  inductive SnRed : SemSet -> SemRel
  | beta {S1 S2 Δ Γ A B b t} :
    SnNor S1 Δ Γ A t ->
    SnRed S2 Δ Γ B ((λ[A] b) `• t) b[su t .: 𝐬0, .id Ty]
  | tbeta {S Δ Γ K P b t} :
    SnRed S Δ Γ P ((Λ[K] b) •[t]) b[.id Term, su t .: 𝐬0]
  | step_app {S1 S2 Δ Γ A B f a f'} :
    SnRed S1 Δ Γ (A -:> B) f f' ->
    SnRed S2 Δ Γ B (f `• a) (f' `• a)
  | step_tapp {S1 S2 Δ Γ K P P' f A f'} :
    SnRed S1 Δ Γ (∀[K] P) f f' ->
    P' = P[su A .: 𝐬0] ->
    SnRed S2 Δ Γ P' (f •[A]) (f' •[A])
end

@[simp]
abbrev SemFam : Kind -> Type
| ★ => SemSet
| A -:> B => SemFam A -> SemFam B

@[simp]
def SemFam.empty : (K : Kind) -> SemFam K
| ★ => λ _ _ _ _ => False
| _ -:> B => λ _ => empty B

def ξcons {K : Kind} (x : SemFam K) (ξ : Nat -> (K : Kind) -> SemFam K) : Nat -> (K : Kind) -> SemFam K
| 0, K' => if e : K = K' then x %simp [e] else .empty K'
| n + 1, K => ξ n K

infixl:70 " .: " => ξcons

def LR (ξ : Nat -> (K : Kind) -> SemFam K) : Ty -> (K : Kind) -> SemFam K
| t#x, K => ξ x K
| λ[_] B, _ -:> Bk => λ F => LR (F .: ξ) B Bk
| F •[Ak] A, Bk => LR ξ F (Ak -:> Bk) $ LR ξ A Ak
| A -:> B, ★ => λ Δ Γ T t =>
  match T, t with
  | A' -:> B', λ[_] t => sorry
  | _, _ => False
  --∀ (a : Action Term), SnNor (LR ξ A ★) Δ Γ
| ∀[K] P, ★ => sorry
| _, K => SemFam.empty K



end SystemFOmega
