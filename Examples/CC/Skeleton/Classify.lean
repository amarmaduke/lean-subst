import Examples.CC.Typing
open LeanSubst

namespace CC

inductive Skeleton where
| star
| arr : Skeleton -> Skeleton -> Skeleton
deriving DecidableEq

inductive Class where
| term
| type (k : Skeleton)
| kind (k : Skeleton)
| superkind

@[simp]
def Class.up : Class -> Class
| term => type .star
| type k => kind k
| kind _ => superkind
| superkind => superkind

def Class.pi : Class -> Class -> Option Class := sorry

def Class.lam : Class -> Class -> Option Class := sorry

def Class.app : Class -> Class -> Option Class := sorry

def Term.class (γ : Nat -> Class) : Term -> Option Class
| univ .type => some $ .kind .star
| univ .kind => none
| #x => γ x
| Π[A] B => do
  let A <- A.class γ
  let B <- B.class (A.:γ)
  A.pi B
| λ[A] t => do
  let A <- A.class γ
  let t <- t.class (A.:γ)
  A.lam t
| f `• a => do
  let f <- f.class γ
  let a <- a.class γ
  f.app a

end CC
