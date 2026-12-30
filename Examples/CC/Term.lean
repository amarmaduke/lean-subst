
import LeanSubst

open LeanSubst

namespace CC

inductive Univ where
| type | kind

inductive Term where
| univ : Univ -> Term
| var : Nat -> Term
| lam : Term -> Term -> Term
| app : Term -> Term -> Term
| pi : Term -> Term -> Term

attribute [coe] Term.univ

instance : Coe Univ Term where
  coe := Term.univ

notation "★" => Term.univ Univ.type
notation "□" => Term.univ Univ.kind
prefix:max "#" => Term.var
notation "λ[" t1 "]" t2 => Term.lam t1 t2
notation t1 " `• " t2 => Term.app t1 t2
notation:65 "Π[" t1 "] " t2:65 => Term.pi t1 t2

#leansubst var Term.var
#leansubst bind Term at pos 1 in Term.pi
#leansubst bind Term at pos 1 in Term.lam
#leansubst generate Term

end CC
