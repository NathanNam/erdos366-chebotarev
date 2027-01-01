import SK1678Move
import SK1678Reduction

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


open Finset Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
variable {v : FinPlace E} {κ a u : ℝ} (Z : ScaledModel v κ) (I : Sector)
    (g : Gal(E/ℚ)) {q N r s : ℕ} (D : Band)
    {Ω : Type} [Finite Ω] [Nonempty Ω] {B : Env Ω} {m : ℕ} {A : Type} [Fintype A]
    {M : Matrix (Fin m) A E} {gain : Fin m → ℝ} {ord : A ≃ Fin (Fintype.card A)} {f : A → ℝ}
set_option maxHeartbeats 1900000
set_option maxRecDepth 17500

theorem recover1678 (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (he : D.hi*(a+u) ≤ Erdos366.Rho.top v.resPrime N r s)
    (h : secure1666 v.resPrime.val M gain ord f)
    (hm : ∀ i, 0 < gain i → ∀ b, M i b ∈ integral1664 E v.resPrime.val)
    (lim : ∀ i, 0 < gain i → gain i/(G:ℝ)^2 ≤ u)
    (X : A → Ω → 𝓞 E) (hX : ∀ b, B.Typed I (X b))
    (R : Read Z.series (fun _ => B)) (c : A)
    (hmid : Read.tap (up a) (fun _ => X c) ≤ R)
    (hprev : ∀ b, ord b < ord c → Read.tap (up (a+u)) (fun _ => X b) ≤ R)
    (hrow : ∀ i, 0 < gain i →
      (arithmetic Z I (incl v) g a q r s (D.up 0 (gain i/(G:ℝ)^2))).read
        (fun _ y => ∑ b, red1664 v.resPrime.property r (M i b) *
          modO (v.resPrime.val^r) (X b y)) ≤ R) :
    (arithmetic Z I (incl v) g 0 q r s (D.up 0 (a+f c/(G:ℝ)^2))).read
        (fun _ y => modO (v.resPrime.val^r) (X c y)) ≤ R ∧
    (arithmetic Z I (incl v) g a q r s (D.up 0 (f c/(G:ℝ)^2))).read
        (fun _ y => modO (v.resPrime.val^r) (X c y)) ≤ R := by
  have range : 0 ≤ f c ∧ f c / (G:ℝ)^2 ≤ u := by
    obtain ⟨last,_,_,_,_,hf,hg,hl⟩ := h
    by_cases hsome : ∃ i, last i = c
    · obtain ⟨i,rfl⟩ := hsome
      rw [hg i]
      exact ⟨i.property.le,lim _ i.property⟩
    · have eq : f c = 0 := by
        rw [hf]
        exact sum_eq_zero fun i _ => ite_eq_right fun e => hsome ⟨i,e⟩
      rw [eq,zero_div]
      exact ⟨le_rfl,hu⟩
  let t := f c/(G:ℝ)^2
  have ht : 0 ≤ t := div_nonneg range.1 (sq_nonneg _)
  have hT := add_nonneg ha ht
  have eT : D.hi*(a+t) ≤ Erdos366.Rho.top v.resPrime N r s :=
    (mul_le_mul_of_nonneg_left (add_le_add_right range.2 a) D.hi_pos.le).trans he
  let Y (i : Fin m) (y : Ω) := ∑ b, red1664 v.resPrime.property r (M i b) *
    modO (v.resPrime.val^r) (X b y)
  have hY (i) : B.Typed I (Y i) := by
    intro y y' hy
    exact sum_congr rfl fun b _ => by rw [hX b hy]
  have tx : B.Typed I (fun y => modO (v.resPrime.val^r) (X c y)) :=
    fun _ _ h' => congrArg _ (hX c h')
  have avail : (arithmetic Z I (incl v) g 0 q r s (D.up 0 (a+t))).read
        (fun _ y => modO (v.resPrime.val^r) (X c y)) ≤ R := by
    refine Read.le_iff.mpr fun W y hy => (World.sees_read (.of_forall fun _ => tx)).mpr
      ⟨hy.assigns,?_⟩
    have exactTap (b : A) (hb : Read.tap (up (a+t)) (fun _ => X b) ≤ R) :
        HasCell211 Z I g q r s D.lo D.hi (a+t) W (fun j ω => X b (y j ω)) := by
      have typed := hy.assigns.typed (.of_forall fun _ => hX b)
      have zero := hy.assigns.zero.map (fun _ => X b)
      exact cellExact211 Z I g q r s _ _ _ hκ D.pos hT
        ((World.hasTapMod_iff_at typed zero).mpr (World.sees_tap.mp (hy.mono hb)).2)
    by_cases hc : 0 < f c
    · obtain ⟨w,z,eq⟩ := relation1678 v.resPrime.property r h hm c hc
      let F := univ.filter (fun i => f c ≤ gain i)
      let J := univ.filter (fun b => ord b < ord c)
      have row (i : Fin m) (hi : i ∈ F) :
          W.Has (arithmetic Z I (incl v) g 0 q r s (D.up 0 (a+t)))
            (fun j ω => Y i (y j ω)) := by
        have hfi := (mem_filter.mp hi).2
        have hgi := hc.trans_le hfi
        have he' : D.hi*(a+gain i/(G:ℝ)^2) ≤ Erdos366.Rho.top v.resPrime N r s :=
          (mul_le_mul_of_nonneg_left (add_le_add_right (lim i hgi) a) D.hi_pos.le).trans he
        have hh := ((World.sees_read (.of_forall fun _ => hY i)).mp (hy.mono (hrow i hgi))).2
        exact World.Has.mono hh (lower1678 (D:=D) hκ hq hn hr hs ha ht
          (div_le_div_of_nonneg_right hfi (sq_nonneg _)) he')
      have earlier (b : A) (hb : b ∈ J) :
          W.Has (arithmetic Z I (incl v) g 0 q r s (D.up 0 (a+t)))
            (fun j ω => modO (v.resPrime.val^r) (X b (y j ω))) := by
        apply exactTap b
        refine le_trans ?_ (hprev b (mem_filter.mp hb).2)
        refine Read.le_iff.mpr fun V y' hy' => World.sees_tap.mpr ⟨hy'.assigns,?_⟩
        exact (World.sees_tap.mp hy').2.cool (fun _ => by
          rw [temp_up,temp_up]; exact add_le_add_right range.2 a)
      have left := weighted1678 (W:=W) (g:=g) (I:=I) (D:=D) hκ hq hn hr hs hT eT F w
        (fun i j ω => Y i (y j ω)) row
      have right := weighted1678 (W:=W) (g:=g) (I:=I) (D:=D) hκ hq hn hr hs hT eT J z
        (fun b j ω => modO (v.resPrime.val^r) (X b (y j ω))) earlier
      exact (World.Has.sub left right).congr (.of_forall fun j => funext fun ω =>
        eq (fun b => X b (y j ω)))
    · apply exactTap c
      have h0 : t = 0 := by unfold t; rw [le_antisymm (le_of_not_gt hc) range.1,zero_div]
      rwa [h0,add_zero]
  refine ⟨avail,?_⟩
  refine Read.le_iff.mpr fun W y hy => (World.sees_read (.of_forall fun _ => tx)).mpr
    ⟨hy.assigns,?_⟩
  have h₀ := ((World.sees_read (.of_forall fun _ => tx)).mp (hy.mono avail)).2
  have raised := raised1560 (I:=I) (g:=g) (Z:=Z) (X := fun j ω => X c (y j ω))
    hκ hq hn hr hs D.pos hT eT ha h₀ (World.sees_tap.mp (hy.mono hmid)).2
  rw [add_sub_cancel_left] at raised
  exact raised

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recover1678
