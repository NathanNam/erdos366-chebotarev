import SK600End
import SK160MeshBase

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open WindowPrice Finset
open scoped BigOperators
attribute [local instance] Cone.costs
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L) (I : Band)
  (D : Finset Gal(E/ℚ))


omit [IsGalois ℚ E] in
theorem fiber630 (hc : currentBands d p)
    (h : ∀ g (u : ℝ), 0 < u → (d.marked i.val l g u ↔ g ∈ D ∧ u ∈ I)) :
    fiber596 d p i l = D.image (fun g => (l,g,I)) := by
  have hmem (g) (hg : g ∈ D) : (l,g,I) ∈ p.current i := by
    obtain ⟨J,hJ,hIJ⟩ := current_cover d p hc i l g I (fun u hu =>
      (h g u (I.mem_pos hu)).mpr ⟨hg,hu⟩)
    have hJI : J ≤ I := fun u hu =>
      ((h g u (J.mem_pos hu)).mp (((hc i l g).1 u (J.mem_pos hu)).mpr ⟨J,hJ,hu⟩)).2
    exact (le_antisymm hJI hIJ) ▸ hJ
  ext ⟨k,g,J⟩
  constructor
  · intro hm
    obtain ⟨hJ,hkl⟩ := mem_filter.mp hm
    change k = l at hkl
    subst k
    have hs := (h g _ J.pos).mp (((hc i l g).1 J.lo J.pos).mpr ⟨J,hJ,J.lo_mem⟩)
    have he := current_same d p hc i l g hJ (hmem g hs.1) J.lo_mem hs.2
    subst J
    exact mem_image.mpr ⟨g,hs.1,rfl⟩
  · intro hm
    obtain ⟨g',hg',he⟩ := mem_image.mp hm
    exact he ▸ (show (l,g',I) ∈ fiber596 d p i l from mem_filter.mpr ⟨hmem g' hg',rfl⟩)

omit [IsGalois ℚ E] in
theorem part630 (h : fiber596 d p i l = D.image (fun g => (l,g,I))) (T : ℝ) :
    part596 d p a i l T = ∑ b : Fin (batch G), ∑ g ∈ D,
      Test.win (win592 d p l (g,a,i,b)) (expanded d l I p.κ₀ p.pos G) T := by
  have hi : Function.Injective (fun g : Gal(E/ℚ) => (l,g,I)) :=
    fun _ _ e => congrArg (fun z : L × Gal(E/ℚ) × Band => z.2.1) e
  let c : Current d := .inl (.inl i)
  change project d p (onX d) a c
      (windows d p a (onX d c) T p.κ₀ p.pos (fiber596 d p i l)) = _
  conv_rhs => rw [Finset.sum_comm]
  simp only [windows,h,Finset.sum_image hi.injOn,map_sum]
  refine sum_congr rfl fun g _ => sum_congr rfl fun b _ => ?_
  erw [project,Test.win,Test.pull_run,Cmd.pull]
  rfl

omit [IsGalois ℚ E] in
theorem normal630 {w Y : ℝ} (hw : 0 ≤ w)
    (hy : Y = Real.sqrt (1 + rmsCap d p a i l ^ 2)) :
    (∑ b : Fin (batch G), w *
        ((𝔼 φ : E →+* ℂ, 𝔼 x, (‖φ (sample592 d p l (a,i,b) x)‖^2+1))/Y^2)) ≤
      ∑ _b : Fin (batch G), w := by
  have hf : 1 ≤ Y := (floor244 d p a i l).trans_eq hy.symm
  have hm : Real.sqrt (squareMean d p a (.inl i) l) ≤ rmsCap d p a i l := le_max_right _ _
  have hm' : squareMean d p a (.inl i) l + 1 ≤ Y^2 := by
    rw [hy,Real.sq_sqrt (by positivity)]
    linarith only [(Real.sqrt_le_iff.mp hm).2]
  rw [← Finset.mul_sum,← Finset.sum_div,mean593,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_comm (batch G : ℝ) w]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos
    (zero_lt_one.trans_le (show 1 ≤ Y from hf)))).mpr ?_) hw
  exact mul_le_mul_of_nonneg_left hm' (batch_pos G).le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fiber630
#print axioms Erdos366.Skeleton.Neutral.part630
#print axioms Erdos366.Skeleton.Neutral.normal630
