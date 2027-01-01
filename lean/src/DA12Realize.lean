import DA12Budget

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

/-- One choice of all auxiliary integers, made before the true
periods, list length and target phases are known. The bound is uniform
even for H up to G⁴. The large circle is indexed by none. -/
theorem realize (k : ℕ) {G L : ℝ} (g : exp L = G)
    (hl : 100 ≤ L) (hb : (exponent k:ℝ)+2 ≤ L)
    (hk : (k:ℝ)+1 ≤ G) (hf : (k.factorial:ℝ) ≤ G) :
    ∃ m : Circles k → ℕ, (∀ i, 0 < m i) ∧
      (Pairwise fun i j => Nat.Coprime (m i) (m j)) ∧
      (∀ i, target k G L i ≤ mesh L*m i ∧ mesh L*m i ≤ target k G L i+1) ∧
      ∀ R : Circles k → ℝ, (∀ i, |R i - mesh L*m i| ≤ halo L) →
      ∀ H : ℕ, (H:ℝ) ≤ G^4 →
      ∀ x : Fin H → Circles k → ℝ, (∀ j i, 0 ≤ x j i ∧ x j i < R i) →
      ∃ t : Fin H → ℝ, (∀ j, 4*G < t j ∧ t j < exp ((exponent k:ℝ)*L^2)) ∧
        (∀ j l, j < l → t j + 4*G < t l) ∧
        ∀ j i, ∃ q : ℕ, (q:ℝ) < exp ((exponent k:ℝ)*L^2) ∧
          |t j - (x j i + q*R i)| < exp (-(L^2))/50 := by
  have hg : 100 ≤ G := by linarith only [g,hl,add_one_le_exp L]
  have lg : 10 ≤ L := by linarith only [hl]
  obtain ⟨m,pos,pair,bands⟩ := targets k g lg hk hf
  refine ⟨m,pos,pair,bands,?_⟩
  intro R near H hH x ph
  have ht := mesh_pos L
  have hv := product_bound hg hk g lg hH (m:=m) (fun i => (bands i).2)
  have cost := room hl hb
  have he : 0 < halo L := exp_pos _
  have hs : halo L < mesh L :=
    lt_of_le_of_lt (le_mul_of_one_le_left he.le (one_le_exp_iff.mpr (by positivity))) cost
  have small := (mul_le_mul_of_nonneg_right hv he.le).trans cost.le
  have space := big_gap (L:=L) hg pos (bands none).1
  obtain ⟨n,size,gap,errors⟩ := simultaneous pos pair ht hs space small near x ph
  have bound (j : Fin H) : (n j:ℝ) < exp ((exponent k:ℝ)*L^2) :=
    lt_of_lt_of_le (by exact_mod_cast (size j).2) hv
  refine ⟨fun j => mesh L * n j,fun j => ⟨(size j).1,?_⟩,gap,?_⟩
  · exact lt_of_le_of_lt (mul_le_of_le_one_left (Nat.cast_nonneg _) (mesh_one L)) (bound j)
  · intro j i
    obtain ⟨q,hq,_,e⟩ := errors j i
    refine ⟨q,lt_of_le_of_lt (by exact_mod_cast hq) (bound j),?_⟩
    exact e.trans_le (by unfold mesh; linarith)

end
end Erdos366.Phases
