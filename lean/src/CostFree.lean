import BoxMaximum

/-! The zero-weight grid value for each cover mark over a prime
outside 6a when the order in a-1 is zero or at least two. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {E : Type} [Field E] [NumberField E] {Z u : E} {p : Nat.Primes} {a b : ℕ}

/-- One of the two signed quartic equations holds for the cube of
the given root. No averaging or irreducibility is needed. -/
theorem cost_free_chart {A B : ℤ} {ζ U : ℂ_[p]} {r : ℝ}
    (hp : 3 < p.val) (hr : r = 0 ∨ 2 ≤ r)
    (ha : VExact p.val (A:ℂ_[p]) 0) (hb : VExact p.val (B:ℂ_[p]) r)
    (hab : B=A+1) (hz : ζ^2+ζ+1=0) (hu : FullPoly (A:ℂ_[p]) U=0) :
    ∃ f : Flag, f.form=1 ∧ VExact p.val (f.first ζ U) 0 ∧
      Integral (prism p) (f.chart ζ U) := by
  obtain ⟨X,hX⟩ := IsAlgClosed.exists_pow_nat_eq (B:ℂ_[p]) (show 0<2 by decide)
  have hx : X^2=(A:ℂ_[p])+1 := by rw [hX,hab]; push_cast; rfl
  let g := fun Y : ℂ_[p] => (U^3)^4-8*Y*(U^3)^3+18*(U^3)^2-27
  have he : g X * g (-X) = 0 := by
    rw [← hu]
    unfold g FullPoly
    linear_combination -64*U^18*hx
  obtain ⟨Y,hY,hy⟩ : ∃ Y : ℂ_[p], Y^2=(B:ℂ_[p]) ∧ g Y=0 := by
    rcases mul_eq_zero.mp he with h|h
    · exact ⟨X,hX,h⟩
    · exact ⟨-X,by rw [neg_sq,hX],h⟩
  have h0 : VExact p.val (Y^2-1) 0 := by rw [hY,← hX,hx,add_sub_cancel_right]; exact ha
  exact (goodFamily (prism p) hp hr h0 hb hY hz (U^3) U hy rfl).2.2.2.2

theorem cost_free_witness (hadj : b+1=a) (hb : 0<b) (hp : 5 ≤ p.val) (hd : ¬ p.val ∣ a)
    (hr : b.factorization p.val = 0 ∨ 2 ≤ b.factorization p.val)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (v : PPlace E p.val) :
    ∃ t : Test p, BoxLocal (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)) t ∧
      t.w=0 ∧ net t=0 ∧ t.f.form=1 := by
  have hA : VExact p.val ((-(a:ℤ):ℤ):ℂ_[p]) 0 := by
    have h := (valNat p (show 0<a by omega)).neg
    rw [Nat.factorization_eq_zero_of_not_dvd hd,Nat.cast_zero] at h
    simpa using h
  have hB : VExact p.val ((-(b:ℤ):ℤ):ℂ_[p]) (b.factorization p.val) := by
    simpa using (valNat p hb).neg
  let σ := atPlace p v
  have hZ : (σ Z)^2+σ Z+1=0 := by simpa using congrArg σ hz
  have hU : FullPoly ((-(a:ℤ):ℤ):ℂ_[p]) (σ u)=0 := by
    simpa [FullPoly,map_ofNat] using congrArg σ hu
  obtain ⟨f,hf,hc,hs,he⟩ :=
    cost_free_chart (by omega) (by exact_mod_cast hr) hA hB (by omega) hZ hU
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

theorem cost_free_zero (hadj : b+1=a) (hb : 0<b) (hp : 5 ≤ p.val) (hd : ¬ p.val ∣ a)
    (hr : b.factorization p.val = 0 ∨ 2 ≤ b.factorization p.val)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (v : PPlace E p.val)
    {t : Test p} (ht : Fits t (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u))) (hw : t.w=0) :
    net t=0 := by
  obtain ⟨w,hw',h0,he,_⟩ := cost_free_witness hadj hb hp hd hr hz hu v
  have hm : t.middle=false := Bool.eq_false_iff.mpr (fun e => by have := (ht.2.2 e).2; omega)
  exact (zero_order_eq ht hw'.1 hw h0 (hm.trans hw'.2.2.1.symm)).trans he

theorem cost_free_grid (hadj : b+1=a) (hb : 0<b) (hp : 5 ≤ p.val) (hd : ¬ p.val ∣ a)
    (hr : b.factorization p.val = 0 ∨ 2 ≤ b.factorization p.val)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (v : PPlace E p.val) :
    0 ≤ gridMax (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)) := by
  obtain ⟨t,ht,_,he,_⟩ := cost_free_witness hadj hb hp hd hr hz hu v
  apply le_csSup _ (show 0 ∈ boxValues (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)) from ⟨t,ht,he⟩)
  have hset : boxValues (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)) =
      (gridList (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)) : Set ℝ) :=
    Set.ext (fun _ => mem_gridList.symm)
  rw [hset]
  exact (finite_toSet _).bddAbove

end
end Global366
#check Global366.cost_free_witness
#check Global366.cost_free_grid
#print axioms Global366.cost_free_chart
#print axioms Global366.cost_free_witness
#print axioms Global366.cost_free_zero
#print axioms Global366.cost_free_grid
