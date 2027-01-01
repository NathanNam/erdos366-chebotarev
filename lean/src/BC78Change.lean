import BC78Gate

namespace Erdos366.GateExpansion
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I J B C : Sector} {H : ℝ}
variable {X Y G : α → Type}
    [∀ i, AddCommGroup (X i)]
    [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {a a' : W.Val X} {b b' : W.Val Y}

/-- Change of representatives only needs one ordinary tap on each of b and a'. -/
theorem raw_change_all (g : Between B J C) (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    (m : ∀ i, X i →+ Y i →+ G i)
    (ta : W.Typed B a) (tb : W.Typed C b) (ta' : W.Typed B a') (tb' : W.Typed C b')
    {v w : ℝ} (ea : W.At (up v) a') (eb : W.At (up w) b)
    (da : ∀ h : ℝ, W.At (up h) (a-a')) (db : ∀ h : ℝ, W.At (up h) (b-b')) (h : ℝ) :
    Masked W I J h (applyPair W m a b - applyPair W m a' b') := by
  have p := transparent g l r j (fun i x y => m i x y) (ta.sub ta') tb (da v) eb (Or.inl da) h
  have q := transparent g l r j (fun i x y => m i x y) ta' (tb.sub tb') ea (db w) (Or.inr db) h
  have eq : applyPair W m a b - applyPair W m a' b' =
      applyPair W m (a-a') b + applyPair W m a' (b-b') := by
    funext i z
    simp only [applyPair,Pi.sub_apply,Pi.add_apply,map_sub,AddMonoidHom.sub_apply,sub_add_sub_cancel]
  rw [eq]
  exact mask_plus j p q

theorem gate_change (g : Between B J C) (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    (m : ∀ i, X i →+ Y i →+ G i)
    (ta : W.Typed B a) (tb : W.Typed C b) (ta' : W.Typed B a') (tb' : W.Typed C b')
    {v w : ℝ} (ea : W.At (up v) a') (eb : W.At (up w) b)
    (da : ∀ h : ℝ, W.At (up h) (a-a')) (db : ∀ h : ℝ, W.At (up h) (b-b'))
    {z z' : W.Val G} (p : Fragment W I J (applyPair W m a b) z)
    (q : Fragment W I J (applyPair W m a' b') z') (h : ℝ) :
    W.At (up h) (z-z') :=
  transfer j p q (raw_change_all g l r j m ta tb ta' tb' ea eb da db h)

end
end Erdos366.GateExpansion
