import W19Source

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
    {r : Type} [Fintype r]

/-- A different bounded probe may be specified on each coordinate. -/
def product (P : r → BProbe L I X) : BProbe L I (V r X) where
  raw := Probe.pi (fun j => (P j).raw)
  floor := Probe.le_iff.mpr (fun W z hz =>
    World.has_tap.mpr ⟨hz.typed, World.at_pi.mpr (fun j =>
      (World.has_tap.mp ((World.has_pi.mp hz j).mono (P j).floor)).2)⟩)
  bd := by
    refine ⟨I.mass * (∑ j, (P j).cap),le_of_eq ?_⟩
    rw [Probe.len_pi,Finset.mul_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => (P j).len_raw

theorem product_cap (P : r → BProbe L I X) :
    (product P).cap = ∑ j, (P j).cap := by
  apply BProbe.scale_inj u I
  rw [BProbe.scale_cap,map_sum]
  simp_rw [BProbe.scale_cap]
  exact Probe.len_pi _

theorem product_mono {P Q : r → BProbe L I X} (h : ∀ j, P j ≤ Q j) :
    product P ≤ product Q := by
  refine BProbe.le_iff.mpr fun Ω y hy => World.has_pi.mpr fun j => ?_
  exact (World.has_pi.mp hy j).mono (BProbe.raw_mono (h j))

theorem product_bottom :
    product (fun _ : r => (⊥ : BProbe L I X)) = ⊥ := by
  rw [← BProbe.cap_eq_zero,product_cap]
  simp

theorem product_shift (P : r → BProbe L I X) (b : Plane) :
    (product P).raw.shift b = Probe.pi (fun j => (P j).raw.shift b) := by
  have e (Ω : World L) (x : Ω.Val (V r X)) :
      Ω.Has ((product P).raw.shift b) x ↔
        Ω.Has (Probe.pi (fun j => (P j).raw.shift b)) x := by
    change Ω.Has ((Probe.pi (fun j => (P j).raw)).shift b) x ↔ _
    rw [has_shifted,World.has_pi,World.has_pi]
    exact forall_congr' fun j => (has_shifted Ω (P j).raw b _).symm
  exact le_antisymm (Probe.le_iff.mpr fun Ω x => (e Ω x).mpr)
    (Probe.le_iff.mpr fun Ω x => (e Ω x).mp)

end
end Erdos366.Diagonal
