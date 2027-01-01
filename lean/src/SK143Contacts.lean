import SK143Terms

/-! Exchange the finite packet and leaf lists with the finite weighted
place sum. Its support is supplied by the fixed integral stage. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Global366 Global366.SlotEnergy Global366.GainLink.Packet
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8100

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d)

omit [IsGalois ℚ E] in
theorem weightedFamily (s : Finset Nat.Primes) {I : Type} [Fintype I]
    (f : I → (p : Nat.Primes) → PPlace E p.val → ℝ) :
    weighted E s (fun p v => ∑ i, f i p v) = ∑ i, weighted E s (f i) := by
  unfold weighted
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := s)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem contactIdentity (q : Profile (Aut E))
    (hz : ∀ p ∉ b.pr, ∀ v : PPlace E p.val,
      fullContactAt (d.mesh.z 0) d.mesh.M v q = 0) :
    weighted E b.pr (fun _ v => fullContactAt (d.mesh.z 0) d.mesh.M v q) =
      d.mesh.C q := by
  unfold Mesh.C fullContact
  rw [tsum_eq_sum (s := b.pr)]
  · rfl
  intro p hp
  unfold fullContactPrime
  exact Finset.sum_eq_zero fun v _ => by rw [hz p hp v, mul_zero]

theorem packetIdentity (hs : support d b) :
    weighted E b.pr (packetContactAt d) = packetContacts d := by
  unfold packetContactAt packetContacts
  rw [weightedFamily b.pr (fun (i : ↥d.positiveMass) _ v =>
    fullContactAt (d.mesh.z 0) d.mesh.M v (counts d.marked i.val))]
  refine Finset.sum_congr rfl fun i _ => contactIdentity d b _ ?_
  exact fun p hp v => ((hs.2 p hp v).2.2.2.1 i).1

theorem leafIdentity (hs : support d b) :
    weighted E b.pr (leafHere d) = leafTotal d := by
  unfold leafHere leafTotal
  rw [weightedFamily b.pr (fun (i : ↥d.positiveMass) _ v =>
    ∑ l, fullContactAt (d.mesh.z 0) d.mesh.M v (SlotEnergy.indicator d.marked i.val l) / Calibration.share d l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weightedFamily b.pr (fun (l : L) _ v =>
    fullContactAt (d.mesh.z 0) d.mesh.M v (SlotEnergy.indicator d.marked i.val l) / Calibration.share d l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← contactIdentity d b _ (fun p hp v => ((hs.2 p hp v).2.2.2.1 i).2 l)]
  unfold weighted
  simp only [Finset.sum_div, mul_div_assoc]

end
end Erdos366.Skeleton.Neutral
