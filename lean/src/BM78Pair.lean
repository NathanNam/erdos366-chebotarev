import BM78Minimum

namespace Erdos366.SupplyGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.CascadeGate
open Erdos366.GateExpansion Erdos366.BinaryGate Erdos366.JointGate
open Erdos366.GateHeat hiding ambient
open Erdos366.FreshGate (ambient)
variable {W : World T} {B C J : Sector} {h z : ℝ} {n : ℕ}
    {F : Type} [Field F] [Finite F]

theorem pair_level {l : Layout ambient B n} {r : Layout ambient C n}
    (j : J ≤ ambient) (g : Erdos366.Nested.Shares B C J)
    {x y : W.Val (fun _ => F)} {a b i : ℕ} (sum : i = a+b)
    (p : Hot W l h z a x) (q : Hot W r h z b y) :
    Level (Term h z (.fork J j g l r) i)
      (fun u => Masked W ambient J u (fun k w => x k w * y k w)) := by
  have gap : Between B J C := Or.inl ⟨g.1,g.2.1⟩
  have hl := Erdos366.ReplaceGate.inside l
  have hr := Erdos366.ReplaceGate.inside r
  let f := fun (_ : α) (u v : F) => u*v
  rcases p with ⟨tx,px|⟨u,tu,px⟩⟩ <;> rcases q with ⟨ty,py|⟨v,tv,py⟩⟩
  · exact .inl (transparent gap hl hr j f tx ty (px 0) (py 0) (.inl px))
  · exact .inl (transparent gap hl hr j f tx ty (px 0) py (.inl px))
  · exact .inl (transparent gap hl hr j f tx ty px (py 0) (.inr py))
  · exact .inr ⟨heat B J C u v,⟨a,b,u,v,tu,tv,sum,rfl⟩,mask_product gap hl hr j f tx ty px py⟩

variable {V : Type} {k : V → Type} [∀ v, Field (k v)] [∀ v, Fintype (k v)]
    {N : V → ℕ}

def coord (W : World T) (v : V) (i : ℕ) (x : W.Val (fun _ => RawRows k N)) :
    W.Val (fun _ => k v) :=
  send W (fun _ => getCoeff N (fun w (_ : Unit) => k w) v i ()) x

def many (W : World T) (l : Layout ambient J n) (h z : ℝ) (v : V)
    (x : W.Val (fun _ => RawRows k N)) :=
  ∀ i < N v, Hot W l h z i (coord W v i x)

def pair (W : World T) (v : V) (x y : W.Val (fun _ => RawRows k N)) (i a : ℕ) :
    W.Val (fun _ => k v) :=
  fun m w => coord W v a x m w * coord W v (i-a) y m w

omit [∀ v, Fintype (k v)] in
theorem apply_sum (v : V) (x y : W.Val (fun _ => RawRows k N)) (i : ℕ)
    (L : List ℕ) (m : α) (w : W.Ω) :
    (L.map (pair W v x y i)).sum m w = (L.map fun a => pair W v x y i a m w).sum := by
  induction L with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,← ih]
    rfl

end
end Erdos366.SupplyGate
