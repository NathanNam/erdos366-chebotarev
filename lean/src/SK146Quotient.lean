import SK145End
import OAI.NumberTheory.Beal.JetBounds.FullRank

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Calibration
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8000

theorem modulusPositive (pr : Finset Nat.Primes) (l : ℕ) : 0 < modulus pr l :=
  pow_pos (Finset.prod_pos fun p _ => p.property.pos) _

theorem dividesLater (pr : Finset Nat.Primes) (l k : ℕ) :
    modulus pr l ∣ modulus pr (l+k) := by
  unfold modulus
  rw [pow_add]
  exact dvd_mul_right _ _

variable {E : Type} [Field E] {m r s : ℕ} (C : Type)

/-- Reduction on the whole tuple, with the modulus of the common group
independent of the height of the tap. -/
def tupleDown (h : r ∣ m) : (C → ModO E m) →+ (C → ModO E r) where
  toFun x c := Jets.reduce h (x c)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem tupleDown_surj (h : r ∣ m) : Function.Surjective (tupleDown (E := E) C h) := by
  intro y
  choose x hx using fun c => Jets.surj_reduce h (y c)
  exact ⟨x,funext hx⟩

theorem tupleDown_comp (h : r ∣ s) (g : s ∣ m) (x : C → ModO E m) :
    tupleDown C h (tupleDown C g x) = tupleDown C (h.trans g) x := by
  funext c
  change Jets.reduce h (Jets.reduce g (x c)) = Jets.reduce (h.trans g) (x c)
  obtain ⟨w,hw⟩ := modO_surjective (x c)
  rw [← hw,Jets.reduce_modO,Jets.reduce_modO,Jets.reduce_modO]

variable [NumberField E] [Fintype C] [NeZero m] [NeZero r]
  {ι : Type} {u : Ultrafilter ι} (L : Series u) (I : Sector)

def prefixPort (h : r ∣ m) (d H : ℝ) :
    Probe L I (fun _ => C → ModO E m) :=
  (Probe.tap (up H) : Probe L I (fun _ => C → ModO E r)).pull
    (up d) (fun _ => tupleDown C h)

/-- The larger modulus and higher tap are both on the right. -/
theorem port_le [NeZero s] (h : r ∣ s) (g : s ∣ m) (d : ℝ) {H V : ℝ} (hv : H ≤ V) :
    prefixPort (E := E) C L I (h.trans g) d H ≤ prefixPort C L I g d V := by
  apply Probe.le_iff.mpr
  intro W x hx
  obtain ⟨hd,ht⟩ := World.has_pull.mp hx
  refine World.has_pull.mpr ⟨hd,?_⟩
  have hm : (Probe.tap (up H) : Probe L I (fun _ => C → ModO E s)) ≤ Probe.tap (up V) :=
    Probe.tap_mono (by simp [hv])
  obtain ⟨hty,hat⟩ := World.has_tap.mp (ht.mono hm)
  have he := (World.has_tap (a := up H)).mpr
    ⟨hty.map (fun _ => tupleDown C h),hat.map (fun _ => tupleDown C h)⟩
  exact he.congr (.of_forall fun i => funext fun w => tupleDown_comp C h g (x i w))

end
end Erdos366.Skeleton.Neutral
