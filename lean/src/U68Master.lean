import U68Transfer

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L63 Global366.Jet.L62 OAI.NumberTheory.Beal.Jets NumberField
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {s t : ℤ} {g h : Fontaine.Branch p K}

variable {u v w : Tilt p} {j k : ℕ}

/-- The two truncations of the common master, at energies at most X. -/
def floorIdeal (K : Type) [Field K] (w : Tilt p) (L : ℕ) : Ideal ((prism p).R K) :=
  Ideal.span ({(p.val:((prism p).R K))^L,cutoff p ((prism p).R K) w} : Set ((prism p).R K))

theorem floor_le (s : ℤ) (g : Fontaine.Branch p K) (hu : u ≠ 0) (hw : w ≠ 0)
    (huw : nu p u ≤ nu p w) {n L : ℕ}
    (hE : (p.val:ℝ)^s * nu p u ≤ (n:ℝ)*Real.log p.val) (hL : j+n-1 ≤ L) :
    floorIdeal K w L ≤ slotJet s g u j := by
  obtain ⟨η,b,hb⟩ := top_multiplier (prism p) (algebraMap (prism p).A ((prism p).R K)) s
    (slotEv (prism p) s g) (slotXi (prism p) s g) (slotEv_incl (prism p) s g)
    (slotEv_zero (prism p) s g) (bracket_mem p u) (bracket_ne_zero p hu)
    (precision_units p s u n hE) (show j+n ≤ L+1 by omega)
  rw [floorIdeal,Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff,slotJet,jet]
  constructor
  · exact Ideal.mem_span_pair.mpr ⟨b,η,by rw [mul_comm b,← hb]; exact sub_add_cancel _ _⟩
  · obtain ⟨c,hc⟩ := map_dvd (algebraMap (prism p).A ((prism p).R K)) (cutoff_dvd p hu hw huw)
    exact Ideal.mem_span_pair.mpr ⟨c,0,by rw [zero_mul,add_zero,mul_comm c]; exact hc.symm⟩

/-- Order in the actual finite quotient. -/
def inMaster (w : Tilt p) (L : ℕ) (I J : Ideal ((prism p).R K)) : Prop :=
  I.map (Ideal.Quotient.mk (floorIdeal K w L)) ≤ J.map (Ideal.Quotient.mk (floorIdeal K w L))

theorem master_test (s : ℤ) (g : Fontaine.Branch p K) (t : ℤ) (h : Fontaine.Branch p K)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hX : nu p w = max (nu p u) (nu p v)) {n L : ℕ} (hk : 1 ≤ k)
    (hE : max ((p.val:ℝ)^s * nu p u) ((p.val:ℝ)^t * nu p v) ≤ (n:ℝ)*Real.log p.val)
    (hL : max j k+n-1 ≤ L) :
    inMaster w L (slotJet s g u j) (slotJet t h v k) ↔
      nu p v ≤ nu p u ∧ (slotXi (prism p) s g)^j ∈ slotJet t h v k := by
  have hb := floor_le t h hv hw (hX.symm ▸ le_max_right (nu p u) (nu p v) :
      nu p v ≤ nu p w) (max_le_iff.mp hE).2 (show k+n-1 ≤ L by omega)
  rw [inMaster,Ideal.map_le_iff_le_comap,Ideal.comap_map_mk hb]
  exact inclusion s g t h hu hv j hk


/-- Both cutoffs contain the master ideal, and the numerical
threshold is sufficient, and exact for a unit binomial. -/
theorem master_transfer (hne : (s,g) ≠ (t,h))
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hX : nu p w = max (nu p u) (nu p v)) {n L : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j)
    (hE : max ((p.val:ℝ)^s * nu p u) ((p.val:ℝ)^t * nu p v) ≤ (n:ℝ)*Real.log p.val)
    (hL : max j k+n-1 ≤ L) :
    let D := nu p v ≤ min (nu p u) (((j-k+1:ℕ):ℝ) * contact s g t h)
    let I := slotJet s g u j
    let J := slotJet t h v k
    floorIdeal K w L ≤ I ∧ floorIdeal K w L ≤ J ∧
    (D → inMaster w L I J) ∧
    (¬ p.val ∣ j.choose (k-1) → (inMaster w L I J ↔ D)) := by
  have hA := floor_le s g hu hw (hX.symm ▸ le_max_left (nu p u) (nu p v) :
      nu p u ≤ nu p w) (max_le_iff.mp hE).1 (show j+n-1 ≤ L by omega)
  have hB := floor_le t h hv hw (hX.symm ▸ le_max_right (nu p u) (nu p v) :
      nu p v ≤ nu p w) (max_le_iff.mp hE).2 (show k+n-1 ≤ L by omega)
  refine ⟨hA,hB,?_,?_⟩
  · rw [inMaster,Ideal.map_le_iff_le_comap,Ideal.comap_map_mk hB]
    exact sufficient hne hu hv hk hkj
  · intro hbin
    rw [inMaster,Ideal.map_le_iff_le_comap,Ideal.comap_map_mk hB]
    exact sharp hne hu hv hk hkj hbin

end
end Erdos366.Jets
