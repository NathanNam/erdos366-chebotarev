import TwelveEndpoint

/-! Replace the complete list of 24 marks by eight cubic fibres. Both
factorizations keep multiplicities, even in the presence of zero roots. -/
namespace Global366.SlotEnergy.Component.Joint
open Polynomial Read366
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [IsAlgClosed K]

theorem oct_split (K : Type) [Field K] [IsAlgClosed K] (A : ℤ) :
    ∃ R : Fin 8 → K, ∀ z : K, Read366.evalInt z (Orbit93.P (-A-1)) = ∏ i, (z-R i) := by
  let P := Orbit93.P (-A-1)
  let f := P.map (algebraMap ℤ K)
  have hm : P.Monic := Orbit93.monic_P _
  have hd : f.natDegree = 8 := (hm.natDegree_map _).trans (Orbit93.degree_P _)
  have hs := IsAlgClosed.splits f
  obtain ⟨R,hR⟩ := Fontaine93.indexProd f.roots
    (hs.natDegree_eq_card_roots.symm.trans hd)
  refine ⟨R, fun z => ?_⟩
  rw [← hR, ← hs.eval_eq_prod_roots_of_monic (hm.map _)]
  exact (eval_map_algebraMap P z).symm

def octRoots (K : Type) [Field K] [IsAlgClosed K] (A : ℤ) : Fin 8 → K :=
  Classical.choose (oct_split K A)

theorem octRoots_spec (A : ℤ) (z : K) :
    Read366.evalInt z (Orbit93.P (-A-1)) = ∏ j, (z-octRoots K A j) :=
  Classical.choose_spec (oct_split K A) z

def octCube (x : K) : K :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 3))

theorem octCube_spec (x : K) : (octCube x)^3 = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 3))

omit [IsAlgClosed K] in
theorem oct_compose (A : ℤ) (z : K) :
    Read366.evalInt z (coverPoly A) = Read366.evalInt (z^3) (Orbit93.P (-A-1)) := by
  rw [evalCover]
  simp [FullPoly, Read366.evalInt, Orbit93.P, map_ofNat]
  ring

theorem oct_lift_list {A : ℤ} {R : Fin 8 → K}
    (hR : ∀ z, Read366.evalInt z (Orbit93.P (-A-1)) = ∏ i, (z-R i)) :
    ∃ U : Idx → K, (∀ z, Read366.evalInt z (coverPoly A) = ∏ i, (z-U i)) ∧
      ∀ g : K → ℝ, (∀ u v, u^3 = v^3 → g u = g v) →
        (∑ i, g (U i)) = 3 * ∑ j, g (octCube (R j)) := by
  choose C hc hp using fun j => splitCube (R j)
  let e : Idx ≃ Fin 8 × Fin 3 := Fintype.equivOfCardEq (by norm_num [Idx])
  let V := fun i : Fin 8 × Fin 3 => C i.1 i.2
  refine ⟨V ∘ e,fun z => ?_,fun g hg => ?_⟩
  · rw [oct_compose,hR,show (∏ i, (z-(V ∘ e) i)) = ∏ i, (z-V i) from
      e.prod_comp (fun i => z-V i), Fintype.prod_prod_type]
    simp only [V,hp]
  · rw [show (∑ i, g ((V ∘ e) i)) = ∑ i, g (V i) from
      e.sum_comp (fun i => g (V i)), Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he (k : Fin 3) : g (C i k) = g (octCube (R i)) :=
      hg _ _ ((hc i k).trans (octCube_spec (R i)).symm)
    simp [V,he]

variable [Infinite K] {A : ℤ} {U : Idx → K}

theorem oct_reduce_sum (hU : ∀ z, Read366.evalInt z (coverPoly A) = ∏ i, (z-U i))
    (g : K → ℝ) (hg : ∀ u v, u^3 = v^3 → g u = g v) :
    (∑ i, g (U i)) = 3 * ∑ j, g (octCube (octRoots K A j)) := by
  obtain ⟨V,hV,hh⟩ := oct_lift_list (K:=K) (octRoots_spec A)
  obtain ⟨π,hπ⟩ := root_permutation U V
    ((eval_factorization _ U hU).symm.trans (eval_factorization _ V hV))
  rw [← hh g hg]
  simp_rw [hπ]
  exact Equiv.sum_comp π (fun i => g (V i))

theorem oct_reduce (hU : ∀ z, Read366.evalInt z (coverPoly A) = ∏ i, (z-U i))
    (g : K → ℝ) (hg : ∀ u v, u^3 = v^3 → g u = g v) :
    (∑ i, g (U i))/24 = (∑ j, g (octCube (octRoots K A j)))/8 := by
  rw [oct_reduce_sum hU g hg]
  ring

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms oct_split
#print axioms octRoots
#print axioms octRoots_spec
#print axioms octCube
#print axioms octCube_spec
#print axioms oct_compose
#print axioms oct_lift_list
#print axioms oct_reduce_sum
#print axioms oct_reduce
