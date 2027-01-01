import SK183BandSum

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Global366 Global366.SlotEnergy Erdos366.Skeleton.ShortRows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (D : Mesh) (i : S) (σ : Gal(E/ℚ))
  (s ρ : ℝ)

def cellPrimes183 (m : ℕ) :=
  (finiteResonant183 D s ρ).toFinset.filter fun p => resonant D s ρ p m

theorem memCell183 (m : ℕ) (p : Nat.Primes) :
    p ∈ cellPrimes183 D s ρ m ↔ resonant D s ρ p m := by
  rw [cellPrimes183,Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨(Set.Finite.mem_toFinset _).mpr ⟨m,h⟩,h⟩⟩

theorem cellIcc183 {m : ℕ} (hm : m < D.N) (p : Nat.Primes) :
    p ∈ cellPrimes183 D s ρ m ↔
      (p.val : ℝ) ∈ Set.Icc (ρ*s / D.z (m+1)) (s / D.z m) :=
  (memCell183 D s ρ m p).trans (resonantIcc183 D s ρ p hm)

theorem resonantUnion183 :
    (finiteResonant183 D s ρ).toFinset =
      (Finset.range D.N).biUnion (cellPrimes183 D s ρ) := by
  ext p
  rw [Set.Finite.mem_toFinset,Finset.mem_biUnion]
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m,Finset.mem_range.mpr hm.1,(memCell183 D s ρ m p).mpr hm⟩
  · rintro ⟨m,_,hm⟩
    exact ⟨m,(memCell183 D s ρ m p).mp hm⟩

/-- Exact finite disjoint-cell decomposition, with endpoint
convention and arithmetic label retained at every place. -/
theorem poleCells183 (hs : 0 < s) (hρ : 1 < ρ) :
    poleSum183 d D i σ s ρ =
      ∑ m ∈ Finset.range D.N, ∑ p ∈ cellPrimes183 D s ρ m, ∑ v : PPlace E p.val,
        v.val.place.weight * ((d.scalar i ((frob v.val)⁻¹ * σ)
          ((D.z m + D.z (m+1))/2) : ℝ) * Real.log p.val) := by
  rw [poleSum183,resonantUnion183,Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p hp =>
      Finset.sum_congr rfl fun v _ => ?_
    have hv : v.val.resPrime = p := Subtype.ext v.property
    have hr : resonant D s ρ v.val.resPrime m := hv.symm ▸ (memCell183 D s ρ m p).mp hp
    rw [scalarOn183 d D i σ hs hρ v.val m hr]
  · intro m _ k _ hmk
    refine Finset.disjoint_left.mpr fun p hm hk => hmk ?_
    exact resonantUnique183 D hs hρ ((memCell183 D s ρ m p).mp hm)
      ((memCell183 D s ρ k p).mp hk)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cellPrimes183
#print axioms Erdos366.Skeleton.Neutral.memCell183
#print axioms Erdos366.Skeleton.Neutral.cellIcc183
#print axioms Erdos366.Skeleton.Neutral.resonantUnion183
#print axioms Erdos366.Skeleton.Neutral.poleCells183
