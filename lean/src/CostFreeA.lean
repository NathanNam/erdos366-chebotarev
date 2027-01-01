import CostRoots
import CostFree

/-! An exact zero-weight test at every place above a prime at least five
dividing the cover parameter to order at least three. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {E : Type} [Field E] [NumberField E] {Z u : E} {p : Nat.Primes} {a : ℕ}

theorem cost_free_witness_a (ha : 0<a) (hp : 5 ≤ p.val) (hm : 3 ≤ a.factorization p.val)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (v : PPlace E p.val) :
    ∃ t : Test p, BoxLocal (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)) t ∧
      t.w=0 ∧ net t=0 ∧ t.f.form=1 := by
  let σ := atPlace p v
  have hZ : (σ Z)^2+σ Z+1=0 := by simpa using congrArg σ hz
  have hU : FullPoly ((-(a:ℤ):ℤ):ℂ_[p]) (σ u)=0 := by
    simpa [FullPoly,map_ofNat] using congrArg σ hu
  obtain ⟨f,hf,hc,hs,he⟩ := ordinaryChart (prism p) (by omega) hZ
    (Cost.cover_UJet (prism p) ha hp hm hU).ok
  let t : Test p := ⟨f,f.chart (σ Z) (σ u),0,false⟩
  have ht : Fits t (σ (1-u)) (σ (Z-Z^2*u)) := by
    rw [map_sub,map_sub,map_mul,map_pow,map_one]
    exact ⟨⟨_,hc.ne,hs,f.representative hc⟩,le_rfl,by simp [t]⟩
  refine ⟨t,⟨ht,Or.inl rfl,rfl,0,by decide,by simp [t]⟩,rfl,?_,hf⟩
  have hi := direct_lower (prism p) (cells _ _ hs) le_rfl (usual (prism p) le_rfl hs he)
    (show Extra (prism p) t.s (G 0) (H 0 0) 0 0 from Or.inl rfl)
  simp [bands,G,H] at hi
  apply le_antisymm ((zero_ceiling ht (Or.inl rfl)).trans_eq (Cprime_tail hp))
  simpa [t,net,D] using mul_nonneg hi (Real.log_natCast_nonneg p.val)

theorem cost_free_zero_a (ha : 0<a) (hp : 5 ≤ p.val) (hm : 3 ≤ a.factorization p.val)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (v : PPlace E p.val)
    {t : Test p} (ht : Fits t (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u))) (hw : t.w=0) :
    net t=0 := by
  obtain ⟨w,hw',h0,he,_⟩ := cost_free_witness_a ha hp hm hz hu v
  have hm0 : t.middle=false := Bool.eq_false_iff.mpr (fun e => by have := (ht.2.2 e).2; omega)
  exact (zero_order_eq ht hw'.1 hw h0 (hm0.trans hw'.2.2.1.symm)).trans he

theorem cost_free_grid_a (ha : 0<a) (hp : 5 ≤ p.val) (hm : 3 ≤ a.factorization p.val)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (v : PPlace E p.val) :
    0 ≤ gridMax (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)) := by
  obtain ⟨t,ht,_,he,_⟩ := cost_free_witness_a ha hp hm hz hu v
  apply le_csSup _ (show 0 ∈ boxValues (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)) from ⟨t,ht,he⟩)
  have hset : boxValues (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)) =
      (gridList (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)) : Set ℝ) :=
    Set.ext (fun _ => mem_gridList.symm)
  rw [hset]
  exact (finite_toSet _).bddAbove

end
end Global366
#check Global366.cost_free_grid_a
#print axioms Global366.cost_free_witness_a
#print axioms Global366.cost_free_zero_a
#print axioms Global366.cost_free_grid_a
