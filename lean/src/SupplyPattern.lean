import SupplySort

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

structure Pattern (K : Type) [Field K] [NumberField K] (Z : ℕ) where
  q : Port → ℕ
  bound : ∀ i, q i ≤ 2*Z
  mask : Port → Aut K → Prop

namespace Station
variable (A : Station K M) (R : Ask K Z)

def readPacket (B : Pattern K Z) (X : ℝ) :=
  A.extn B.q X + A.core (fun i g => if B.mask i g then Z else 0)

def seedPattern (K : Type) [Field K] [NumberField K] (Z : ℕ) : Pattern K Z :=
  ⟨fun _ => 0,fun _ => Nat.zero_le _,fun _ _ => True⟩
def upperPattern : Pattern K Z :=
  ⟨R.H,fun i => (R.cap i).trans (by omega),fun _ _ => False⟩
def lowerPattern : Pattern K Z :=
  ⟨R.L,fun i => Nat.le_trans (R.ordered i) (Nat.le_trans (R.cap i) (show Z ≤ 2*Z by omega)),R.select⟩
def freshPattern (B : Request K (2*Z)) (k : ℕ) (hk : 0 < k) (t : ℕ) : Pattern K Z :=
  ⟨B.next k (t+1),fun i => ((B.between hk (t+1)).2 i).trans (B.bound i),fun _ _ => False⟩

theorem packet_seed (Z : ℕ) (X : ℝ) :
    A.readPacket (seedPattern K Z) X = A.seed Z := by
  funext g u
  simp [readPacket,seedPattern,extn,seed]

theorem packet_upper (X : ℝ) : A.readPacket (upperPattern R) X = A.extn R.H X := by
  funext g u
  simp [readPacket,upperPattern,core]

theorem packet_lower (X : ℝ) : A.readPacket (lowerPattern R) X = A.feed R X := rfl

theorem packet_fresh (B : Request K (2*Z)) (hk : 0 < k) (t : ℕ) (X : ℝ) :
    A.readPacket (freshPattern (Z:=Z) B k hk t) X = A.fresh B k t X := by
  funext g u
  simp [readPacket,freshPattern,core,fresh]
end Station

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.packet_seed
#print axioms Station.packet_upper
#print axioms Station.packet_lower
#print axioms Station.packet_fresh
