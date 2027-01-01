import SK1664Ring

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


open Erdos366.Skeleton.BasisUse
open scoped NumberField BigOperators
set_option maxHeartbeats 430000
omit [IsGalois ℚ E]
variable {p : ℕ} (hp : p.Prime) (r : ℕ) {N : ℕ}
    {A B : Type} [Fintype A] [Fintype B]
omit [Fintype A] in
theorem row1664 {z : Fin N → E} (hz : ∀ j, z j ∈ integral1664 E p)
    (W : Matrix (Fin N) A (𝓞 E)) (a : A) :
    red1664 hp r (∑ j, z j * (W j a:E)) =
      ∑ j, red1664 hp r (z j) * modO (p^r) (W j a) := by
  rw [redSum1664 hp r Finset.univ (fun j => z j * (W j a:E)) (fun j _ =>
    (integral1664 E p).mul_mem (hz j) (int1664 p (W j a)))]
  exact Finset.sum_congr rfl fun j _ => by
    rw [redMul1664 hp r (hz j) (int1664 p (W j a)),redInt1664]

omit [Fintype A] [Fintype B] in
theorem forward1664 {W : Matrix (Fin N) A (𝓞 E)} {U : Matrix (Fin N) B (𝓞 E)}
    {mark : A → Prop} {h : Fin N → ℝ} {w : ℝ} {v : Fin N → E}
    (H : forwardUse p W U mark h w v) :
    ∃ c z : Fin N → ModO E (p^r),
      (∀ j, red1664 hp r (v j) = c j + z j ∧ (h j < w → c j = 0)) ∧
      (∀ a, ¬ mark a → (∑ j, z j * modO (p^r) (W j a)) = 0) ∧
      (∀ a, (∑ j, red1664 hp r (v j) * modO (p^r) (W j a)) =
        (∑ j, c j * modO (p^r) (W j a)) + (∑ j, z j * modO (p^r) (W j a))) ∧
      ∀ b, (∑ j, red1664 hp r (v j) * modO (p^r) (U j b)) =
        (∑ j, c j * modO (p^r) (U j b)) + (∑ j, z j * modO (p^r) (U j b)) := by
  obtain ⟨c,z,hc,hw,_⟩ := H
  have hz (j) := safe1664 (hc j).2.2.1
  have hv (j) : red1664 hp r (v j) = red1664 hp r (c j) + red1664 hp r (z j) := by
    rw [(hc j).1,redAdd1664 hp r (safe1664 (hc j).2.1) (hz j)]
  refine ⟨fun j => red1664 hp r (c j),fun j => red1664 hp r (z j),?_,?_,?_,?_⟩
  · exact fun j => ⟨hv j,fun lt => (congrArg (red1664 hp r) ((hc j).2.2.2 lt)).trans (redZero1664 hp r)⟩
  · intro a ha
    rw [← row1664 hp r hz W a,(hw a).2 ha,redZero1664]
  · intro a
    simp only [hv,add_mul,Finset.sum_add_distrib]
  · intro b
    simp only [hv,add_mul,Finset.sum_add_distrib]

theorem sweep1664 {M : Matrix (Fin N) A E} {gain : Fin N → ℝ}
    {ord : A ≃ Fin (Fintype.card A)} (H : sweepUse p M gain ord)
    (hM : ∀ i, 0 < gain i → ∀ a, M i a ∈ integral1664 E p) :
    let I := {i // 0 < gain i}
    ∃ (last : I → A) (c : I → Fin N → ModO E (p^r)), Function.Injective last ∧
      ∀ i, (∀ j, gain j < gain i.val → c i j = 0) ∧
        let out := fun a => ∑ j, c i j * red1664 hp r (M j a)
        out (last i) = 1 ∧ ∀ a, ord (last i) < ord a → out a = 0 := by
  intro I
  obtain ⟨last,c,hl,hc⟩ := H
  refine ⟨last,fun i j => red1664 hp r (c i j),hl,?_⟩
  intro i
  obtain ⟨hi,h₀,h₁⟩ := hc i
  refine ⟨fun j hj => (congrArg (red1664 hp r) ((hi j).2 hj)).trans (redZero1664 hp r),?_⟩
  have ht (j) (a) : c i j * M j a ∈ integral1664 E p := by
    by_cases hg : 0 < gain j
    · exact (integral1664 E p).mul_mem (safe1664 (hi j).1) (hM j hg a)
    rw [(hi j).2 ((le_of_not_gt hg).trans_lt i.property),zero_mul]
    exact (integral1664 E p).zero_mem
  have hrow (a) :
      (∑ j, red1664 hp r (c i j) * red1664 hp r (M j a)) =
        red1664 hp r (∑ j, c i j * M j a) := by
    rw [redSum1664 hp r Finset.univ (fun j => c i j * M j a) (fun j _ => ht j a)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hg : 0 < gain j
    · exact (redMul1664 hp r (safe1664 (hi j).1) (hM j hg a)).symm
    rw [(hi j).2 ((le_of_not_gt hg).trans_lt i.property),redZero1664,zero_mul,zero_mul,redZero1664]
  dsimp only at h₀ h₁ ⊢
  constructor
  · rw [hrow,h₀,redOne1664]
  · intro a ha
    rw [hrow,(h₁ a).2 ha,redZero1664]

set_option maxHeartbeats 580000 in
theorem layerSweep1664 (W : Matrix (Fin N) A (𝓞 E)) (v : Fin N → Fin N → E)
    {gain : Fin N → ℝ} {ord : A ≃ Fin (Fintype.card A)}
    (H : sweepUse p (Matrix.of fun i a => ∑ j, v i j * (W j a:E)) gain ord)
    (hv : ∀ i, 0 < gain i → ∀ j, safe p (v i j)) :
    let I := {i // 0 < gain i}
    ∃ (last : I → A) (c : I → Fin N → ModO E (p^r)), Function.Injective last ∧
      ∀ i, (∀ j, gain j < gain i.val → c i j = 0) ∧
        let out := fun a => ∑ j, c i j * ∑ k, red1664 hp r (v j k) * modO (p^r) (W k a)
        out (last i) = 1 ∧ ∀ a, ord (last i) < ord a → out a = 0 := by
  intro I
  have hz (i) (hi : 0 < gain i) (j) := safe1664 (hv i hi j)
  have hm (i : Fin N) (hi : 0 < gain i) (a : A) :
      (∑ j, v i j * (W j a:E)) ∈ integral1664 E p :=
    (integral1664 E p).sum_mem fun j _ =>
      (integral1664 E p).mul_mem (hz i hi j) (int1664 p (W j a))
  obtain ⟨last,c,hl,hc⟩ := sweep1664 hp r
    (M := Matrix.of fun i a => ∑ j, v i j * (W j a:E)) (gain:=gain) (ord:=ord) H hm
  refine ⟨last,c,hl,?_⟩
  intro i
  obtain ⟨h₀,h₁⟩ := hc i
  refine ⟨h₀,?_⟩
  have eq (a : A) :
      (∑ j, c i j * ∑ k, red1664 hp r (v j k) * modO (p^r) (W k a)) =
        ∑ j, c i j * red1664 hp r (∑ k, v j k * (W k a:E)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hg : 0 < gain j
    · rw [row1664 hp r (hz j hg) W a]
    rw [h₀ j ((le_of_not_gt hg).trans_lt i.property),zero_mul,zero_mul]
  simp only [Matrix.of_apply] at h₁
  exact ⟨(eq (last i)).trans h₁.1,fun a ha => (eq a).trans (h₁.2 a ha)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.row1664
#print axioms Erdos366.Skeleton.Neutral.forward1664
#print axioms Erdos366.Skeleton.Neutral.sweep1664
#print axioms Erdos366.Skeleton.Neutral.layerSweep1664
