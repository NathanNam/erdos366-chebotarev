import SK182FlagAxes
import SK182Tiles
import SK182FlagRank

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Beal
open Erdos366.ManyBlocks Erdos366.BlockFlag Erdos366.TwoBlocks Erdos366.HeadBlock
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 7500

open Global366 Global366.SlotEnergy
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

variable [IsGalois ℚ E] (b : Stage d) (m : ℕ)
local notation "dimX" => Fintype.card (Padded d)
local notation "dimY" => Fintype.card (Coord n S)
local notation "π₀" => layout dimX dimY

theorem permRow182 (u : Fin (dimX + dimY) → 𝓞 E)
    (f : Current d → 𝓞 E) (hu : ∀ j, u (axes182 d b j) = f j)
    (z : Current d → ModO E m) :
    Prefix.row (dvd_refl m) u (perm182 d b m z) = dotMod m f z := by
  rw [Primary.self_row]
  change (∑ j, modO m (u j) * perm182 d b m z j) = ∑ j, modO m (f j) * z j
  rw [← Equiv.sum_comp (axes182 d b) (fun j => modO m (u j) * perm182 d b m z j)]
  exact Finset.sum_congr rfl fun j _ => by rw [permAt182,hu]

variable [NeZero m] {ι : Type} {s : Ultrafilter ι} (A : Series s)
    (I : Sector) (a : ℝ) {δ : Type}

/-- A sublist of the mixed tests, in any order, is supplied by the
mixed probe. The floor and both coefficient reductions are unchanged. -/
theorem forms182 (M : Matrix (TestIndex d) (Current d) (𝓞 E))
    (h : TestIndex d → ℝ) (u : δ → Fin (dimX + dimY) → 𝓞 E) (c : δ → ℝ)
    (r : δ → TestIndex d) (l : List δ)
    (hu : ∀ i j, u i (axes182 d b j) = M (r i) j)
    (hc : ∀ i, c i = h (r i)) :
    (Prefix.forms A I (up a) (dvd_refl m) u (fun i => up (a + c i)) l).pull
      (up a) (fun _ => perm182 d b m) ≤ rowBlock m A I M h a (testNonempty d) := by
  unfold Prefix.forms
  induction l with
  | nil =>
    rw [List.foldr_nil,Probe.pull_tap]
    refine Probe.le_iff.mpr fun W z hz => ?_
    obtain ⟨i,hi⟩ := testNonempty d
    exact (World.has_pull.mp (World.has_sup'.mp hz i hi)).1
  | cons j l ih =>
    rw [List.foldr_cons,Probe.pull_sup]
    refine sup_le ih ?_
    simp only [hc]
    refine Probe.le_iff.mpr fun W z hz => ?_
    have ht := World.has_sup'.mp hz (r j) (Finset.mem_univ _)
    obtain ⟨hf,hj⟩ := World.has_pull.mp ht
    refine World.has_pull.mpr ⟨hf,World.has_pull.mpr
      ⟨hf.post_tap (fun _ => perm182 d b m),?_⟩⟩
    exact hj.congr (.of_forall fun k => funext fun w =>
      (permRow182 d b m (u j) (M (r j)) (hu j) (z k w)).symm)

theorem unperm182 {r : ℕ} [NeZero r] (h : r ∣ m) (H : ℝ) :
    (Prefix.known A I (up a) (up H)
      (Prefix.coord (Fin (dimX + dimY)) (Prefix.red E h))).pull
      (up a) (fun _ => perm182 d b m) = prefixPort (Current d) A I h a H := by
  apply le_antisymm
  · refine Probe.le_iff.mpr fun W z hz => ?_
    obtain ⟨hf,ht⟩ := World.has_pull.mp hz
    exact World.has_pull.mpr ⟨hf,World.has_pull.mpr
      ⟨hf.post_tap (fun _ => perm182 d b m),ht.post_tap (fun _ => perm182 d b r)⟩⟩
  · refine Probe.le_iff.mpr fun W z hz => ?_
    obtain ⟨hf,hr⟩ := World.has_pull.mp hz
    have ht := (World.has_pull.mp hr).2
    let g : (Fin (dimX + dimY) → ModO E r) →+ (Current d → ModO E r) :=
      { toFun z := z ∘ axes182 d b, map_zero' := rfl, map_add' := by intros; rfl }
    refine World.has_pull.mpr ⟨hf,(ht.post_tap (fun _ => g)).congr
      (.of_forall fun i => funext fun z' => funext fun j => ?_)⟩
    exact permAt182 d b r (tupleDown (Current d) h (z i z')) j

variable (p : Nat.Primes) (v : PPlace E p.val)

theorem stageDiff182 (i : Fin dimX) (j : Current d) :
    Primary.difference (left π₀)
        (fun k => BlockFlag.pad π₀ ((b.rows.submatrix b.xOrd.symm b.yOrd.symm) k))
        i (axes182 d b j) =
      localBasis d b p v (b.readAt.symm (.inl (b.xOrd.symm i))) j := by
  rw [localBasis,Matrix.of_apply,Equiv.apply_symm_apply]
  cases j with
  | inl k =>
    rw [axesLeft182,Primary.difference,Pi.sub_apply,BlockFlag.pad,join_left,Pi.zero_apply,
      sub_zero,Primary.axis,Pi.single_apply]
    change (if left π₀ (b.xOrd k) = left π₀ i then 1 else 0) =
      (if b.xOrd.symm i = k then 1 else 0)
    have e : left π₀ (b.xOrd k) = left π₀ i ↔ b.xOrd.symm i = k := by
      rw [(left_inj π₀).eq_iff,Equiv.symm_apply_eq,eq_comm]
    simp only [e]
  | inr j =>
    rw [axesRight182,Primary.difference,Pi.sub_apply,BlockFlag.pad,join_right,Primary.axis,
      Pi.single_eq_of_ne (crossed π₀ i (b.yOrd j)).symm,zero_sub,
      Matrix.submatrix_apply,Equiv.symm_apply_apply]
    rfl

theorem stageOuter182 (i : Fin dimY) (j : Current d) :
    outerRows π₀ ((flag d b p v).submatrix b.yOrd.symm b.yOrd.symm) i
      (axes182 d b j) = localBasis d b p v (b.readAt.symm (.inr (b.yOrd.symm i))) j := by
  rw [localBasis,Matrix.of_apply,Equiv.apply_symm_apply,outerRows,BlockFlag.pad]
  cases j with
  | inl k =>
    rw [axesLeft182,join_left]
    rfl
  | inr j =>
    rw [axesRight182,join_right,Matrix.submatrix_apply,Equiv.symm_apply_apply]
    rfl

variable {G : ℕ} (t : Option S → ℝ) (U : ℝ)
  (a₀ : Calibration.Plan d G) (Z : ScaledModel v.val a₀.κ₀)
  (q : Places d a₀)

/-- Pulling the two ordered lists back to the actual mixed alphabet
costs no depth. This is precisely the W term for self precision. -/
theorem flagPull182
    (B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) dimY)
    (R : Bases (𝓞 E) B)
    (hR : (assemble B R).val =
      (flag d b p v).submatrix b.yOrd.symm b.yOrd.symm)
    (hd : ∀ j, shifted B (offset182 d t) j =
      t (SlotEnergy.block (b.yOrd.symm j)) + w d b p v (b.yOrd.symm j)) :
    let f := a₀.floor q.1
    let W := Prefix.forms Z.series a₀.out (up f) (dvd_refl m)
        (Primary.difference (left π₀) (fun i => BlockFlag.pad π₀ (graphRows182 d b i)))
        (fun _ => up (f + U)) Finset.univ.toList ⊔
      tapsAt π₀ (dvd_refl m) Z.series a₀.out (up f)
        (fun j => up (f + shifted B (offset182 d t) j))
        ((assemble B R).val.map (modO m)) Finset.univ.toList
    W.pull (up f) (fun _ => perm182 d b m) ≤ mixedFlags d b t U p v a₀ Z m q := by
  intro f W
  unfold W
  rw [hR,← taps_agree,Probe.pull_sup]
  refine sup_le ?_ ?_
  · exact forms182 d b m Z.series a₀.out f (localBasis d b p v) (localDepth d b t U p v)
      _ (fun _ => U) (fun i => b.readAt.symm (.inl (b.xOrd.symm i))) Finset.univ.toList
      (stageDiff182 d b p v) (fun i => by rw [localDepth,Equiv.apply_symm_apply,Sum.elim_inl])
  · exact forms182 d b m Z.series a₀.out f (localBasis d b p v) (localDepth d b t U p v)
      _ (shifted B (offset182 d t)) (fun i => b.readAt.symm (.inr (b.yOrd.symm i)))
      Finset.univ.toList (stageOuter182 d b p v)
      (fun i => by rw [localDepth,Equiv.apply_symm_apply,Sum.elim_inr,hd])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.permRow182
#print axioms Erdos366.Skeleton.Neutral.forms182
#print axioms Erdos366.Skeleton.Neutral.unperm182
#print axioms Erdos366.Skeleton.Neutral.stageDiff182
#print axioms Erdos366.Skeleton.Neutral.stageOuter182
#print axioms Erdos366.Skeleton.Neutral.flagPull182
