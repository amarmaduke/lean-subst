import Examples.SystemFOmega.Typing
import Examples.SystemFOmega.Kinding.Normalization
open LeanSubst

namespace SystemFOmega

mutual
  def Ty.normal : Ty -> Bool
  | λ[A] t => t.normal
  | ∀[K] P => P.normal
  | A -:> B => A.normal && B.normal
  | t => t.neutral

  def Ty.neutral : Ty -> Bool
  | t#x => true
  | f `• a => f.neutral && a.normal
  | _ => false
end

def Ty.reduce : Ty -> Ty
| (λ[_] b) `• t => b[su t .: 𝐬0]
| f `• t => f.reduce `• t
| t => t


def Ty.is_lam : Ty -> Bool
| λ[_] _ => true
| _ => false

def Ty.normalize : Ty -> Option Ty
| t#x => t#x
| A -:> B => do
  let A' <- A.normalize
  let B' <- B.normalize
  A' -:> B'
| ∀[K] P => do
  let P' <- P.normalize
  ∀[K] P'
| λ[A] t => do
  let t' <- t.normalize
  λ[A] t'
| f `• a => do
  let f' <- f.normalize
  let a' <- a.normalize
  match f' with
  | λ[_] t => normalize (t[su a .: 𝐬0])
  | t => t `• a'
partial_fixpoint

theorem Ty.normalize_idempotent {z : Ty} : {t : Ty} -> t.normalize = some z -> z.normalize = some z
| t#x, e => sorry
| A -:> B, e => by
  simp [Ty.normalize] at e
  replace ⟨z1, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  replace ⟨z2, e2, e3⟩ := Option.bind_eq_some_iff.1 e2
  have ih1 := normalize_idempotent e1
  have ih2 := normalize_idempotent e2
  injection e3 with e3; subst e3
  simp [Ty.normalize, ih1, ih2]
| ∀[K] P, e => sorry
| λ[A] t, e => sorry
| f `• a, e1 => by
  simp [Ty.normalize] at e1
  replace ⟨z1, e1, e2⟩ := Option.bind_eq_some_iff.1 e1
  replace ⟨z2, e2, e3⟩ := Option.bind_eq_some_iff.1 e2
  have ih1 := normalize_idempotent e1
  have ih2 := normalize_idempotent e2
  cases z1
  case' lam A b =>
    simp at e3
    sorry
  all_goals
    simp at e3; subst e3
    simp [Ty.normalize, ih1, ih2]

namespace Kinding
mutual
  theorem SnNor.normalize {S t} : SnNor S t -> ∃ t', t.normalize = some t'
  | .lam j1 j2 =>
    have ⟨_, e1⟩ := j2.normalize
    by simp [Ty.normalize, e1]
  | .all j =>
    have ⟨_, e1⟩ := j.normalize
    by simp [Ty.normalize, e1]
  | .arrow j1 j2 =>
    have ⟨_, e1⟩ := j1.normalize
    have ⟨_, e2⟩ := j2.normalize
    by simp [Ty.normalize, e1, e2]
  | .neu j =>
    have ⟨_, e1, e2⟩ := j.normalize
    ⟨_, e1⟩
  | .red j1 j2 =>
    have ⟨t'', e1⟩ := j2.normalize
    sorry --⟨_, sorry⟩

  theorem SnNeu.normalize {S t} : SnNeu S t -> ∃ t', t.normalize = some t' ∧ ¬ t'.is_lam
  | .var => by simp [Ty.normalize, Ty.is_lam]
  | .app j1 j2 => by
    have ⟨w, e1⟩ := j1.normalize
    have ⟨_, e2⟩ := j2.normalize
    simp [Ty.normalize, Ty.is_lam, e1, e2]
    cases w <;> simp
    simp [Ty.is_lam] at e1

  theorem SnRed.normalize {S t t'} : SnRed S t t' -> t'.normalize = t.normalize
  | .beta (b := b) (t := t) j => by
    simp [Ty.normalize]
    sorry
    -- have ⟨z1, e2⟩ : ∃ z1, b.normalize = some z1 := sorry
    -- have ⟨z2, e3⟩ : ∃ z2, t.normalize = some z2 := sorry
    -- simp [Ty.normalize, e2, e3]; sorry
  | .app_step j => by
    sorry
    -- simp [Ty.normalize] at e1
    -- replace ⟨z1, e1, e2⟩ := Option.bind_eq_some_iff.1 e1
    -- replace ⟨z2, e2, e3⟩ := Option.bind_eq_some_iff.1 e2
    -- have lem := j.normalize e1
    -- simp [Ty.normalize, lem, e2, e3]
  | .arrow1 j => sorry
  | .arrow2 j => sorry
  | .all j => sorry
end
end Kinding


end SystemFOmega
