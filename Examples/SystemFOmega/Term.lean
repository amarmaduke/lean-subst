import LeanSubst
open LeanSubst

namespace SystemFOmega

inductive Kind where
| base : Kind
| arrow : Kind -> Kind -> Kind
deriving DecidableEq

notation "★" => Kind.base
infixr:64 " -:> " => Kind.arrow

inductive Ty where
| var : Nat -> Ty
| arrow : Ty -> Ty -> Ty
| all : Kind -> Ty -> Ty
| lam : Kind -> Ty -> Ty
| app : Kind -> Ty -> Ty -> Ty

prefix:max "t#" => Ty.var
infixr:64 " -:> " => Ty.arrow
notation "∀[" K "] " P:65 => Ty.all K P
notation "λ[" K "]" t => Ty.lam K t
notation f " •[" K "] " a => Ty.app K f a
notation f " `• " a => Ty.app Kind.base f a

#leansubst var Ty.var
#leansubst bind Ty at pos 1 in Ty.all
#leansubst bind Ty at pos 1 in Ty.lam
#leansubst generate Ty

inductive Term where
| var : Nat -> Term
| app : Term -> Term -> Term
| lam (A : Ty) (t : Term) : Term
| tapp : Term -> Ty -> Term
| tlam (K : Kind) (t : Term) : Term

prefix:max "#" => Term.var
notation "λ[" A "]" t => Term.lam A t
notation f " `• " a => Term.app f a
notation "Λ[" K "] " t => Term.tlam K t
notation f "•[" A "]" => Term.tapp f A

#leansubst var Term.var
#leansubst bind Term at pos 1 in Term.lam
#leansubst bind Ty at pos 1 in Term.tlam

#leansubst generate Term, Ty

end SystemFOmega
