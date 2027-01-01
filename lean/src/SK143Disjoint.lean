import SK143Terms

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

theorem upperHit {κ : ℝ} {I J : Band} {p : Nat.Primes}
    (h : p ∈ meets κ I J) : J.lo ≤ κ * p.val * I.hi := by
  obtain ⟨m,_,hm⟩ := Finset.mem_biUnion.mp h
  split at hm
  · split at hm
    · obtain rfl := Finset.mem_singleton.mp hm
      exact (by assumption : κ * (m : ℝ) * I.lo ≤ J.hi ∧ J.lo ≤ κ * m * I.hi).2
    · simp at hm
  · simp at hm

/-- Old and current leaves sharing a large prime force a current
endpoint times the prime and share to exceed exp G. -/
theorem witnessLarge (a : Plan d G) {C : ℝ} {k : ℕ} (ho : oldBands d a C k)
    {p : Nat.Primes} (hp : p ∈ large d a) :
    ∃ i : ↥d.positiveMass, ∃ z ∈ a.current i,
      Real.exp G < share d z.1 * p.val * z.2.2.hi := by
  obtain ⟨α,_,h⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨w,hw,h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨z,hz,h⟩ := Finset.mem_biUnion.mp h
  split at h
  · rename_i eq
    refine ⟨i,z,hz,?_⟩
    have hf := (ho.2 α w hw).1
    have hk := upperHit h
    have hn : 0 ≤ share d w.1 := by unfold share; positivity
    have he := hf.trans_le (mul_le_mul_of_nonneg_left hk hn)
    rw [eq] at he
    apply (mul_lt_mul_iff_right₀ a.pos).mp
    convert he using 1
    ring
  · simp at h

/-- Even with G-dependent old labels, every fixed finite set of
primes is eventually disjoint from the large-prime set. -/
theorem disjointLarge (pr : Finset Nat.Primes) (q : ∀ G : ℕ, Plan d G)
    (hg : geometry d q) :
    ∀ᶠ G : ℕ in atTop, Disjoint pr (large d (q G)) := by
  obtain ⟨C,k,_,h⟩ := hg.1
  obtain ⟨N,hN⟩ := h.exists
  have hev : ∀ᶠ G : ℕ in atTop, ∀ p ∈ pr, ∀ i : ↥d.positiveMass, ∀ z ∈ (q N).current i,
      share d z.1 * p.val * z.2.2.hi ≤ Real.exp G := by
    refine (eventually_all_finset _).mpr fun p _ => eventually_all.mpr fun i =>
      (eventually_all_finset _).mpr fun z _ => ?_
    exact (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [hev,h] with G he hG
  refine Finset.disjoint_left.mpr fun p hp hmem => ?_
  obtain ⟨i,z,hz,ht⟩ := witnessLarge d (q G) hG.2.1 hmem
  exact ht.not_ge (he p hp i z (fixedMarker d hG.1 hN.1 hz))

end
end Erdos366.Skeleton.Neutral
