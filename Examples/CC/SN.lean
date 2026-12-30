import Examples.CC.List
import Examples.CC.Typing
open LeanSubst

namespace CC

def SemSet := List Term -> Term -> Term -> Prop
def SemRel := List Term -> Term -> Term -> Term -> Prop

def Kripke (S : SemSet) : SemSet
| Γ, t, A => ∀ {Δ r}, Γ -⟨r⟩> Δ -> S Δ t⟨r⟩ A⟨r⟩

section
set_option quotPrecheck false
set_option hygiene false

local notation:59 S:59 " ↦ " Γ:59 " ⊢nf " t:59 " : " A:59 => SnNor S Γ t A
local notation:59 S:59 " ↦ " Γ:59 " ⊢ne " t:59 " : " A:59 => SnNeu S Γ t A
local notation:59 S:59 " ↦ " Γ:59 " ⊢pe " t:59 " ~> " s:59 " : " A:59 => SnRed S Γ t s A
local notation:59 Γ:59 " ⊢ " t:59 " ≡ " s:59 " ⊣ " Δ:59 => SnConv Γ Δ t s

mutual
  inductive SnNor : SemSet -> SemSet
  | ax {S Γ} :
    S ↦ Γ ⊢nf ★ : □
  | lam {S1 S2 S3 Γ A B t} {u : Univ} :
    Kripke S1 Γ (λ[A] t) (Π[A] B) ->
    S2 ↦ Γ ⊢nf A : u ->
    S3 ↦ A::Γ ⊢nf t : B ->
    S1 ↦ Γ ⊢nf λ[A] t : Π[A] B
  | pi {S1 S2 S3 Γ A B} {u1 u2 : Univ} :
    Kripke S1 Γ (Π[A] B) u2 ->
    S2 ↦ Γ ⊢nf A : u1 ->
    S3 ↦ A::Γ ⊢nf B : u2 ->
    S1 ↦ Γ ⊢nf Π[A] B : u2
  | neu {S Γ A t} :
    S ↦ Γ ⊢ne t : A ->
    S ↦ Γ ⊢nf t : A
  | red {S Γ A t t'} :
    S ↦ Γ ⊢pe t ~> t' : A ->
    S ↦ Γ ⊢nf t' : A ->
    S ↦ Γ ⊢nf t : A
  | conv {S1 S2 Γ A B u t} :
    S1 ↦ Γ ⊢nf t : A ->
    Γ ⊢ A ≡ B ⊣ Γ ->
    S2 ↦ Γ ⊢nf B : u ->
    S1 ↦ Γ ⊢nf t : B

  inductive SnNeu : SemSet -> SemSet
  | var {S Γ A x} {u : Univ} :
    Γ.dget? x = some A ->
    S ↦ Γ ⊢nf A : u ->
    S ↦ Γ ⊢ne #x : A
  | app {S1 S2 S3 Γ A B B' f a} :
    S1 ↦ Γ ⊢ne f : Π[A] B ->
    S2 ↦ Γ ⊢nf a : A ->
    B' = B[su a .: 𝐬0] ->
    S3 ↦ Γ ⊢ne f `• a : B'
  | conv {S1 S2 Γ A B u t} :
    S1 ↦ Γ ⊢ne t : A ->
    Γ ⊢ A ≡ B ⊣ Γ ->
    S2 ↦ Γ ⊢nf B : u ->
    S1 ↦ Γ ⊢ne t : B

  inductive SnRed : SemSet -> SemRel
  | beta {S1 S2 S3 Γ A B b t} {u : Univ} :
    S1 ↦ Γ ⊢nf A : u ->
    S2 ↦ Γ ⊢nf t : A ->
    S3 ↦ Γ ⊢pe (λ[A] b) `• t ~> b[su t .: 𝐬0] : B
  | step_app {S1 S2 Γ A B B' f f' a} :
    S1 ↦ Γ ⊢pe f ~> f' : Π[A] B ->
    B' = B[su a .: 𝐬0] ->
    S2 ↦ Γ ⊢pe f `• a ~> f' `• a : B'
  | conv {S1 S2 Γ A B u t t'} :
    S1 ↦ Γ ⊢pe t ~> t' : A ->
    Γ ⊢ A ≡ B ⊣ Γ ->
    S2 ↦ Γ ⊢nf B : u ->
    S1 ↦ Γ ⊢pe t ~> t' : B

  inductive SnConv : (Γ Δ : List Term) -> (t s : Term) -> Prop where
  | univ {Γ Δ} {u : Univ} :
    Γ ⊢ u ≡ u ⊣ Δ
  | var {S1 S2 Γ Δ A B x}  :
    S1 ↦ Γ ⊢ne #x : A ->
    S2 ↦ Δ ⊢ne #x : B ->
    Γ ⊢ #x ≡ #x ⊣ Δ
  | lam {Γ Δ A1 A2 t1 t2} :
    Γ ⊢ A1 ≡ A2 ⊣ Δ ->
    A1::Γ ⊢ t1 ≡ t2 ⊣ A2::Δ ->
    Γ ⊢ λ[A1] t1 ≡ λ[A2] t2 ⊣ Δ
  | pi {Γ Δ A1 A2 B1 B2} :
    Γ ⊢ A1 ≡ A2 ⊣ Δ ->
    A1::Γ ⊢ B1 ≡ B2 ⊣ A2::Δ ->
    Γ ⊢ Π[A1] B1 ≡ Π[A2] B2 ⊣ Δ
  | app {S1 S2 Γ Δ A1 A2 B1 B2 f1 f2 a1 a2} :
    S1 ↦ Γ ⊢ne f1 : Π[A1] B1 ->
    S2 ↦ Δ ⊢ne f2 : Π[A2] B2 ->
    Γ ⊢ f1 ≡ f2 ⊣ Δ ->
    Γ ⊢ a1 ≡ a2 ⊣ Δ ->
    Γ ⊢ f1 `• a1 ≡ f2 `• a2 ⊣ Δ
  | red_left {S Γ Δ A t t' s} :
    S ↦ Γ ⊢pe t ~> t' : A ->
    Γ ⊢ t' ≡ s ⊣ Δ ->
    Γ ⊢ t ≡ s ⊣ Δ
  | red_right {S Γ Δ A t s s'} :
    S ↦ Δ ⊢pe s ~> s' : A ->
    Γ ⊢ t ≡ s' ⊣ Δ ->
    Γ ⊢ t ≡ s ⊣ Δ
end
end

notation:59 S:59 " ↦ " Γ:59 " ⊢nf " t:59 " : " A:59 => SnNor S Γ t A
notation:59 S:59 " ↦ " Γ:59 " ⊢ne " t:59 " : " A:59 => SnNeu S Γ t A
notation:59 S:59 " ↦ " Γ:59 " ⊢pe " t:59 " ~> " s:59 " : " A:59 => SnRed S Γ t s A
notation:59 Γ:59 " ⊢ " t:59 " ≡ " s:59 " ⊣ " Δ:59 => SnConv Γ Δ t s

theorem Kripke.rename {S Γ Δ r t A} (m : Γ -⟨r⟩> Δ) (h : Kripke S Γ t A) : Kripke S Δ t⟨r⟩ A⟨r⟩ :=
  λ m' => h (m.comp m') %simp

mutual
  theorem SnNor.rename {S Γ Δ r t A} (m : Γ -⟨r⟩> Δ) : S ↦ Γ ⊢nf t : A -> S ↦ Δ ⊢nf t⟨r⟩ : A⟨r⟩
  | .ax => .ax
  | .lam j1 j2 j3 => .lam (j1.rename m) (j2.rename m) (j3.rename $ m.lift _)
  | .pi j1 j2 j3 => .pi (j1.rename m) (j2.rename m) (j3.rename $ m.lift _)
  | .neu j => .neu $ j.rename m
  | .red j1 j2 => .red (j1.rename m) (j2.rename m)
  | .conv j1 j2 j3 => .conv (j1.rename m) (j2.rename m m) (j3.rename m)

  theorem SnNeu.rename {S Γ Δ r t A} (m : Γ -⟨r⟩> Δ) : S ↦ Γ ⊢ne t : A -> S ↦ Δ ⊢ne t⟨r⟩ : A⟨r⟩
  | .var j1 j2 => .var (m.act j1) (j2.rename m)
  | .app j1 j2 e => .app (j1.rename m) (j2.rename m) (by simp [e])
  | .conv j1 j2 j3 => .conv (j1.rename m) (j2.rename m m) (j3.rename m)

  theorem SnRed.rename {S Γ Δ r t t' A} (m : Γ -⟨r⟩> Δ)
    : S ↦ Γ ⊢pe t ~> t' : A -> S ↦ Δ ⊢pe t⟨r⟩ ~> t'⟨r⟩ : A⟨r⟩
  | .beta (S3 := S3) (B := B) (b := b) j1 j2 =>
    SnRed.beta (S3 := S3) (B := B⟨r⟩) (b := b⟨r.lift⟩) (j1.rename m) (j2.rename m) %simp
  | .step_app j e => .step_app (j.rename m) (by simp [e])
  | .conv j1 j2 j3 => .conv (j1.rename m) (j2.rename m m) (j3.rename m)

  theorem SnConv.rename {Γ Γ' Δ Δ' r t s} (m1 : Γ -⟨r⟩> Γ') (m2 : Δ -⟨r⟩> Δ')
    : Γ ⊢ t ≡ s ⊣ Δ -> Γ' ⊢ t⟨r⟩ ≡ s⟨r⟩ ⊣ Δ'
  | .univ => .univ
  | .var j1 j2 => .var (j1.rename m1) (j2.rename m2)
  | .lam (A1 := A1) (A2 := A2) j1 j2 => .lam (j1.rename m1 m2) (j2.rename (m1.lift _) (m2.lift _))
  | .pi (A1 := A1) (A2 := A2) j1 j2 => .pi (j1.rename m1 m2) (j2.rename (m1.lift _) (m2.lift _))
  | .app j1 j2 j3 j4 => .app (j1.rename m1) (j2.rename m2) (j3.rename m1 m2) (j4.rename m1 m2)
  | .red_left j1 j2 => .red_left (j1.rename m1) (j2.rename m1 m2)
  | .red_right j1 j2 => .red_right (j1.rename m2) (j2.rename m1 m2)
end

mutual
  theorem SnNor.refl {S Γ A t} : S ↦ Γ ⊢nf t : A -> Γ ⊢ t ≡ t ⊣ Γ
  | .ax => .univ
  | .lam _ j2 j3 => .lam j2.refl j3.refl
  | .pi _ j2 j3 => .pi j2.refl j3.refl
  | .neu j => j.refl
  | .red j1 j2 => .red_right j1 (.red_left j1 j2.refl)
  | .conv j1 j2 j3 => j1.refl

  theorem SnNeu.refl {S Γ A t} : S ↦ Γ ⊢ne t : A -> Γ ⊢ t ≡ t ⊣ Γ
  | j@(.var _ _) => .var j j
  | .app j1 j2 e => .app j1 j1 j1.refl j2.refl
  | .conv j1 _ j3 => j1.refl
end

theorem SnConv.sym {Γ Δ t s} : Γ ⊢ t ≡ s ⊣ Δ -> Δ ⊢ s ≡ t ⊣ Γ
| .univ => .univ
| .var j1 j2 => .var j2 j1
| .lam j1 j2 => .lam j1.sym j2.sym
| .pi j1 j2 => .pi j1.sym j2.sym
| .app j1 j2 j3 j4 => .app j2 j1 j3.sym j4.sym
| .red_left j1 j2 => .red_right j1 j2.sym
| .red_right j1 j2 => .red_left j1 j2.sym

theorem SnNeu.app_proj {S Γ T t f a} (e : t = f `• a) : S ↦ Γ ⊢ne t : T -> ∃ S T, S ↦ Γ ⊢ne f : T
| var j1 j2 => by injection e
| app (f := f') j1 j2 e' =>
  have e1 : f' = f := by injection e
  ⟨_, _, j1 %simp [e1]⟩
| conv j1 j2 j3 => j1.app_proj e

theorem SnNeu.not_lam {S Γ T A b t} : (e : t = λ[A] b) -> ¬ S ↦ Γ ⊢ne t : T
| e, conv j1 _ _ => j1.not_lam e

theorem SnRed.inversion {S Γ A t t'} : S ↦ Γ ⊢pe t ~> t' : A ->
  (∃ A b a, t = ((λ[A] b) `• a) ∧ t' = b[su a .: 𝐬0])
  ∨ (∃ S' A' f f' a, t = (f `• a) ∧ t' = (f' `• a) ∧ S' ↦ Γ ⊢pe f ~> f' : A')
| beta j1 j2 => .inl ⟨_, _, _, rfl, rfl⟩
| step_app j e => .inr ⟨_, _, _, _, _, rfl, rfl, j⟩
| conv j1 j2 j3 => j1.inversion

theorem SnRed.not_univ {S Γ T u t t'} : (e : t = Term.univ u) -> ¬ S ↦ Γ ⊢pe t ~> t' : T
| e, conv j1 _ _ => j1.not_univ e

theorem SnRed.not_var {S Γ T x t t'} : (e : t = #x) -> ¬ S ↦ Γ ⊢pe t ~> t' : T
| e, conv j1 _ _ => j1.not_var e

theorem SnRed.not_lam {S Γ A T b t t'} : (e : t = λ[A] b) -> ¬ S ↦ Γ ⊢pe t ~> t' : T
| e, conv j1 _ _ => j1.not_lam e

theorem SnRed.not_pi {S Γ A B T t t'} : (e : t = Π[A] B) -> ¬ S ↦ Γ ⊢pe t ~> t' : T
| e, conv j1 _ _ => j1.not_pi e

theorem SnRed.not_neu {S1 S2 Γ T1 T2 t t'} (j : S1 ↦ Γ ⊢ne t : T1)
  : ¬ S2 ↦ Γ ⊢pe t ~> t' : T2
| beta j1 j2 =>
  have ⟨_, _, j'⟩ := j.app_proj rfl
  j'.not_lam rfl |> False.elim
| step_app j1 e1 =>
  have ⟨_, _, j'⟩ := j.app_proj rfl
  j1.not_neu j'
| conv j1 j2 j3 => j1.not_neu j

theorem SnRed.not_app {S1 S2 Γ T1 T2 f a t t'} (e : t = f `• a) (j : S1 ↦ Γ ⊢ne f : T1)
  : ¬ S2 ↦ Γ ⊢pe t ~> t' : T2
| beta j1 j2 => by
  injection e with q1 q2; subst q1 q2
  apply SnNeu.not_lam rfl j
| step_app j1 e1 => by
  injection e with q1 q2; subst q1 q2
  apply SnRed.not_neu j j1
| conv j1 j2 j3 => j1.not_app e j

theorem SnRed.deterministic {S1 S2 Γ1 Γ2 A1 A2 t s1 s2}
  : S1 ↦ Γ1 ⊢pe t ~> s1 : A1 -> S2 ↦ Γ2 ⊢pe t ~> s2 : A2 -> s1 = s2
| beta j1 j2, h =>
  match h.inversion with
  | .inl ⟨A, b, a, e1, e2⟩ => by simp_all
  | .inr ⟨S, A, f, f', a, e1, e2, r⟩ => by
    injection e1 with q1 q2; subst q1 q2 e2
    exfalso; apply SnRed.not_lam rfl r
| step_app j e, h =>
  match h.inversion with
  | .inl ⟨A, b, a, e1, e2⟩ => by
    injection e1 with q1 q2; subst q1 q2 e2
    exfalso; apply SnRed.not_lam rfl j
  | .inr ⟨S, A, f, f', a, e1, e2, r⟩ => by
    injection e1 with q1 q2; subst q1 q2 e2
    have lem := j.deterministic r
    simp [lem]
| conv j1 j2 j3, h => j1.deterministic h

theorem SnConv.red_forward {S Γ Δ A t t' s} (j : S ↦ Γ ⊢pe t ~> t' : A)
  : Γ ⊢ t ≡ s ⊣ Δ -> Γ ⊢ t' ≡ s ⊣ Δ
| univ => j.not_univ rfl |> False.elim
| var j1 j2 => j.not_var rfl |> False.elim
| lam j1 j2 => j.not_lam rfl |> False.elim
| pi j1 j2 => j.not_pi rfl |> False.elim
| app j1 j2 j3 j4 => j.not_app rfl j1 |> False.elim
| red_left j1 j2 => j2 %simp [j1.deterministic j]
| red_right j1 j2 => red_right j1 (j2.red_forward j)

theorem SnConv.trans {Γ Δ Ξ x y z} : Γ ⊢ x ≡ y ⊣ Δ -> Δ ⊢ y ≡ z ⊣ Ξ -> Γ ⊢ x ≡ z ⊣ Ξ
| red_left j1 j2, h => red_left j1 (j2.trans h)
| red_right j1 j2, h => j2.trans (h.red_forward j1)
| univ, h => sorry
| var j1 j2, h => sorry
| lam j1 j2, h => sorry
| pi j1 j2, h => sorry
| app j1 j2 j3 j4, h => sorry

theorem SnConv.pi_inj {Γ Δ A1 A2 B1 B2 t s} (e1 : t = Π[A1] B1) (e2 : s = Π[A2] B2)
  : Γ ⊢ t ≡ s ⊣ Δ -> Γ ⊢ A1 ≡ A2 ⊣ Δ ∧ A1::Γ ⊢ B1 ≡ B2 ⊣ A2::Δ
| @pi _ _ C1 C2 D1 D2 j1 j2 =>
  have ⟨e3, e4⟩ : C1 = A1 ∧ D1 = B1 := by injection e1; simp_all
  have ⟨e5, e6⟩ : C2 = A2 ∧ D2 = B2 := by injection e2; simp_all
  ⟨j1 %simp [e3, e5], j2 %simp [e3, e4, e5, e6]⟩
| red_left j1 j2 => j1.not_pi e1 |> False.elim
| red_right j1 j2 => j1.not_pi e2 |> False.elim

theorem SnConv.not_univ_var {Γ Δ x} {t s u} : (t = Term.univ u) -> (s = #x) -> ¬ Γ ⊢ t ≡ s ⊣ Δ
| e1, _, .red_left j1 _ => j1.not_univ e1
| _, e2, .red_right j1 _ => j1.not_var e2

theorem SnConv.not_pi_var {Γ Δ A B x} {t s} : (t = Π[A] B) -> (s = #x) -> ¬ Γ ⊢ t ≡ s ⊣ Δ
| e1, _, .red_left j1 _ => j1.not_pi e1
| _, e2, .red_right j1 _ => j1.not_var e2

theorem SnConv.not_pi_univ {Γ Δ A B u t s} : (t = Π[A] B) -> (s = Term.univ u) -> ¬ Γ ⊢ t ≡ s ⊣ Δ
| e1, _, .red_left j1 _ => j1.not_pi e1
| _, e2, .red_right j1 _ => j1.not_univ e2

structure StarCtx (Γ : List Term) : Prop where
  act : ∀ {x T}, Γ.dget? x = some T -> ∃ Δ, Γ ⊢ T ≡ ★ ⊣ Δ

theorem StarCtx.cons {Γ Δ A} (j1 : Γ ⊢ A ≡ ★ ⊣ Δ) (j2 : StarCtx Γ) : StarCtx (A::Γ) :=
  ⟨λ {x T} h =>
    match x with
    | 0 =>
      have e : A⟨.add Term 1⟩ = T := by simp_all
      ⟨A::Δ, j1.rename (.succ Γ A) (.succ Δ A) %simp [e]⟩
    | x + 1 =>
      have ⟨B', e1, e2⟩ := dget?_cons_succ h
      have ⟨Δ', lem⟩ := j2.act e1
      ⟨A::Δ', lem.rename (.succ Γ A) (.succ Δ' A) %simp [e2]⟩⟩

theorem SnNeu.star_forced {S Γ T t} (h : StarCtx Γ) : S ↦ Γ ⊢ne t : T -> ∃ Δ, Γ ⊢ T ≡ ★ ⊣ Δ
| var j1 j2 => h.act j1
| app j1 _ e2 =>
  have ⟨_, j1⟩ := j1.star_forced h
  j1.not_pi_univ rfl rfl |> False.elim
| conv j1 j2 j3 =>
  have ⟨_, j1⟩ := j1.star_forced h
  ⟨_, j1.sym.trans j2 |> SnConv.sym⟩

theorem SnNor.consistency {S Γ Δ T t x} (h1 : StarCtx Γ) (h2 : Γ ⊢ T ≡ #x ⊣ Δ) : ¬ S ↦ Γ ⊢nf t : T
| ax => h2.not_univ_var rfl rfl
| lam _ j2 j3 => h2.not_pi_var rfl rfl
| pi _ j2 j3 => h2.not_univ_var rfl rfl
| neu j =>
  have ⟨_, j⟩ := j.star_forced h1
  (j.sym.trans h2).not_univ_var rfl rfl
| red j1 j2 => j2.consistency h1 h2
| conv j1 j2 j3 => j1.consistency h1 (j2.trans h2)

theorem SnNor.consistency_all {S Γ Δ T t x} (h1 : StarCtx Γ) (h2 : Γ ⊢ T ≡ Π[★] #x ⊣ Δ)
  : ¬ SnNor S Γ t T
| ax => h2.sym.not_pi_univ rfl rfl
| lam _ j2 j3 =>
  have ⟨h3, h4⟩ := h2.pi_inj rfl rfl
  j3.consistency (h1.cons h3) h4
| pi _ j2 j3 => h2.sym.not_pi_univ rfl rfl
| neu j =>
  have ⟨_, lem⟩ := j.star_forced h1
  (lem.sym.trans h2).sym.not_pi_univ rfl rfl
| red j1 j2 => j2.consistency_all h1 h2
| conv j1 j2 j3 => j1.consistency_all h1 (j2.trans h2)

end CC
