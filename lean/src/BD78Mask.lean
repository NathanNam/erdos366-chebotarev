import BD78Heat
import BD78Expand

namespace Erdos366.DoubleGate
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
open Erdos366.GateExpansion
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B J : Sector} {V : Type} {v : V} {d : Fin 3 → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : Fin 3 → ℝ} {tag : Fin 3 → Sector}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}
variable {a : Fin 3 → ℕ → W.Val R} {u₁ : W.Val (fun i => Board k (R i))}

theorem pick_cell (hb : B ≤ I) (hy : Fragment W I B (cell k W a) u₁)
    {p : ℕ × ℕ} (hp : p ∈ square k) :
    Fragment W I B (a 0 p.1 * a 1 p.2) (fun i r => u₁ i r (atPair k p)) := by
  let π : ∀ i, Board k (R i) →+ R i := fun _ =>
    ⟨⟨fun m => m (atPair k p),rfl⟩,fun _ _ => rfl⟩
  have h := map_fragment hb π hy
  have e : send W π (cell k W a) = a 0 p.1 * a 1 p.2 := by
    funext i r
    exact entry (fun n => a 0 n i r) (fun n => a 1 n i r) hp
  rw [e] at h
  exact h

def charged (W : World T) (t : ∀ i, R i) (u₁ : W.Val (fun i => Board k (R i)))
    (a : Fin 3 → ℕ → W.Val R) (p : Choice) : W.Val R :=
  fun i r => t i ^ total p * singleTerm (u₁ i r) (fun n => a 2 n i r) p

theorem pair_mem {p : Choice} (hp : p ∈ cube k) : p.2 ∈ square k := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  exact hr

theorem through_child (ho : Situated I (branch tag B J)) (t : ∀ i, R i)
    (hx : Taps W tag c s K D a) (hy : Fragment W I B (cell k W a) u₁)
    {p : Choice} (hp : p ∈ cube k) :
    Masked W I J (treeLevel (temperatures c (slots p) s K D) (branch tag B J))
      (charged W t u₁ a p) := by
  have left := ho.2.2.1
  have first := (lemma_6_10 left.2.1 left.2.2.1 left.2.2.2 left.1
    (fun _ => AddMonoidHom.mul) (hx p 0) (hx p 1)).2.1 _
      (pick_cell left.1 hy (pair_mem hp))
  obtain ⟨tu,fu⟩ := World.has_tap.mp first
  obtain ⟨tc,fc⟩ := World.has_tap.mp (hx p 2)
  exact mask_product ho.2.1 left.1 ho.2.2.2 ho.1
    (fun i u x => t i ^ total p * (u*x)) tu tc fu fc

end
end Erdos366.DoubleGate
