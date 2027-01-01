import SK1702Row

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


open Erdos366.Skeleton.BasisUse Finset Erdos366.Rho Erdos366.SplitDigits
open OAI.NumberTheory.Beal.Profile
open scoped NumberField BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 18500
variable {v : FinPlace E} {κ a w H : ℝ} (Z : ScaledModel v κ) (I : Sector)
    (g : Gal(E/ℚ)) {q N r s : ℕ} (D : Band)
    {m : ℕ} {A B Ω : Type} [Fintype A] [Fintype B] [Finite Ω] [Nonempty Ω] {J : Env Ω}
    (W : Matrix (Fin m) A (𝓞 E)) (U : Matrix (Fin m) B (𝓞 E))
    (X : A → Ω → 𝓞 E) (Y : B → Ω → 𝓞 E) (b : Fin m → E)
    (R : Read Z.series (fun _ => J))

omit [IsGalois ℚ E] [NumberField E] [Finite Ω] [Nonempty Ω] in
theorem typed1702 (hX : ∀ x, J.Typed I (X x)) (hY : ∀ y, J.Typed I (Y y)) :
    ∀ i, J.Typed I (row1702 W U X Y i) := by
  intro i z z' he
  unfold row1702
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun x _ => by rw [hX x he])
    (sum_congr rfl fun y _ => by rw [hY y he])

omit [IsGalois ℚ E] in
theorem floor1702 (r : ℕ) (hx : ∀ x, Read.tap (up a) (fun _ => X x) ≤ R)
    (hy : ∀ y, Read.tap (up a) (fun _ => Y y) ≤ R) :
    Read.tap (up a) (fun _ ω => ∑ i, red1664 v.resPrime.property r (b i) *
      modO (v.resPrime.val^r) (row1702 W U X Y i ω)) ≤ R := by
  refine Read.le_iff.mpr fun V y hy' => World.sees_tap.mpr ⟨hy'.assigns,?_⟩
  have h₁ : V.At (up a) (fun j ω (x : A) => X x (y j ω)) :=
    World.at_pi.mpr fun x => (World.sees_tap.mp (hy'.mono (hx x))).2
  have h₂ : V.At (up a) (fun j ω (z : B) => Y z (y j ω)) :=
    World.at_pi.mpr fun z => (World.sees_tap.mp (hy'.mono (hy z))).2
  refine (h₁.pair h₂).of_factors (.of_forall fun j ω ω' he => ?_)
  have eq (i : Fin m) : row1702 W U X Y i (y j ω) = row1702 W U X Y i (y j ω') := by
    unfold row1702
    exact congrArg₂ (· + ·)
      (sum_congr rfl fun x _ => congrArg (W i x * ·) (congrFun (congrArg Prod.fst he) x))
      (sum_congr rfl fun z _ => congrArg (U i z * ·) (congrFun (congrArg Prod.snd he) z))
  exact sum_congr rfl fun i _ => by rw [eq i]

theorem floorJet1702 (q r s : ℕ) (hκ : 0 < κ) (ha : 0 ≤ a)
    (hX : ∀ x, J.Typed I (X x)) (hY : ∀ y, J.Typed I (Y y))
    (hx : ∀ x, Read.tap (up a) (fun _ => X x) ≤ R)
    (hy : ∀ y, Read.tap (up a) (fun _ => Y y) ≤ R) :
    (arithmetic Z I (incl v) g 0 q r s (D.up 0 a)).read
      (fun _ ω => ∑ i, red1664 v.resPrime.property r (b i) *
        modO (v.resPrime.val^r) (row1702 W U X Y i ω)) ≤ R := by
  have hrow := typed1702 I W U X Y hX hY
  have ht : J.Typed I (fun ω => ∑ i, red1664 v.resPrime.property r (b i) *
      modO (v.resPrime.val^r) (row1702 W U X Y i ω)) := by
    intro y y' e
    exact sum_congr rfl fun i _ => by rw [hrow i e]
  have upper : arithmetic Z I (incl v) g 0 q r s (D.up 0 a) ≤ Probe.tap (up a) := by
    have hle := Erdos366.Tile.upper Z I (incl v) g 0 q r s hκ (D.window_up 0 a) ha
      (Eventually.of_forall fun z => by
        by_cases h : z ∈ D
        · rw [D.up_of_mem _ _ h,max_eq_right ha]
        · rwa [D.up_of_notMem _ _ h])
    rwa [zero_add] at hle
  refine Read.le_iff.mpr fun V y hy' => (World.sees_read (.of_forall fun _ => ht)).mpr
    ⟨hy'.assigns,?_⟩
  have htap := (World.sees_tap.mp (hy'.mono (floor1702 Z W U X Y b R r hx hy))).2
  exact World.Has.mono (World.has_tap.mpr ⟨hy'.assigns.typed (.of_forall fun _ => ht),htap⟩) upper

theorem forward1702 {mark : A → Prop} {h : Fin m → ℝ}
    (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N) (hr : q+N-1 ≤ r) (hs : r < s)
    (ha : 0 ≤ a) (hw : 0 ≤ w) (hwH : w ≤ H)
    (he : D.hi*(a+H) ≤ Erdos366.Rho.top v.resPrime N r s)
    (useb : forwardUse v.resPrime.val W U mark h w b)
    (hX : ∀ x, J.Typed I (X x)) (hY : ∀ y, J.Typed I (Y y))
    (hrw : ∀ i, Read.tap (up (a+h i)) (fun _ => row1702 W U X Y i) ≤ R)
    (hy : ∀ y, Read.tap (up (a+H)) (fun _ => Y y) ≤ R)
    (hx : ∀ x, mark x →
      (arithmetic Z I (incl v) g 0 q r s (D.up 0 (a+H))).read
        (fun _ ω => modO (v.resPrime.val^r) (X x ω)) ≤ R) :
    (arithmetic Z I (incl v) g 0 q r s (D.up 0 (a+w))).read
      (fun _ ω => ∑ i, red1664 v.resPrime.property r (b i) *
        modO (v.resPrime.val^r) (row1702 W U X Y i ω)) ≤ R := by
  have hrow := typed1702 I W U X Y hX hY
  have ht : J.Typed I (fun ω => ∑ i, red1664 v.resPrime.property r (b i) *
      modO (v.resPrime.val^r) (row1702 W U X Y i ω)) := by
    intro y y' e
    exact sum_congr rfl fun i _ => by rw [hrow i e]
  have hT := add_nonneg ha hw
  have eT : D.hi*(a+w) ≤ Erdos366.Rho.top v.resPrime N r s :=
    (mul_le_mul_of_nonneg_left (add_le_add_right hwH a) D.hi_pos.le).trans he
  have lower : arithmetic Z I (incl v) g 0 q r s (D.up 0 (a+w)) ≤
      arithmetic Z I (incl v) g 0 q r s (D.up 0 (a+H)) := by
    simpa only [zero_add] using lower1678 (Z:=Z) (I:=I) (g:=g) (D:=D)
      hκ hq hn hr hs (le_refl (0:ℝ)) hT (add_le_add_right hwH a) (by rwa [zero_add])
  obtain ⟨c,l,t,eq⟩ := split1702 W U X Y v.resPrime.property r useb
  refine Read.le_iff.mpr fun V y hy' => (World.sees_read (.of_forall fun _ => ht)).mpr
    ⟨hy'.assigns,?_⟩
  let jet := arithmetic Z I (incl v) g 0 q r s (D.up 0 (a+w))
  let literal (T : Ω → 𝓞 E) := fun j ω => modO (v.resPrime.val^r) (T (y j ω))
  have full (T : Ω → 𝓞 E) (hT' : J.Typed I T) {u : ℝ} (hu : w ≤ u)
      (tap : Read.tap (up (a+u)) (fun _ => T) ≤ R) :
      V.Has jet (literal T) := by
    have typed := hy'.assigns.typed (.of_forall fun _ => hT')
    have zero := hy'.assigns.zero.map (fun _ => T)
    have hat := (World.sees_tap.mp (hy'.mono tap)).2
    exact cellExact211 Z I g q r s D.lo D.hi (a+w) hκ D.pos hT
      ((World.hasTapMod_iff_at typed zero).mpr
        (hat.cool (fun _ => by rw [temp_up,temp_up]; exact add_le_add_right hu a)))
  have marked (x : A) (hm : mark x) : V.Has jet (literal (X x)) := by
    have tx : J.Typed I (fun z => modO (v.resPrime.val^r) (X x z)) :=
      fun _ _ e => congrArg _ (hX x e)
    exact World.Has.mono ((World.sees_read (.of_forall fun _ => tx)).mp
      (hy'.mono (hx x hm))).2 lower
  have common := weighted1678 (W:=V) (g:=g) (I:=I) (D:=D) hκ hq hn hr hs hT eT
    (univ.filter (fun i => w ≤ h i)) c (fun i => literal (row1702 W U X Y i))
    (fun i hi => full _ (hrow i) (mem_filter.mp hi).2 (hrw i))
  have main := weighted1678 (W:=V) (g:=g) (I:=I) (D:=D) hκ hq hn hr hs hT eT
    (univ.filter mark) l (fun x => literal (X x)) (fun x hx' => marked x (mem_filter.mp hx').2)
  have extra := weighted1678 (W:=V) (g:=g) (I:=I) (D:=D) hκ hq hn hr hs hT eT
    univ t (fun z => literal (Y z)) (fun z _ => full _ (hY z) hwH (hy z))
  exact (World.Has.add (World.Has.add common main) extra).congr
    (.of_forall fun j => funext fun ω => eq (y j ω))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.typed1702
#print axioms Erdos366.Skeleton.Neutral.floor1702
#print axioms Erdos366.Skeleton.Neutral.floorJet1702
#print axioms Erdos366.Skeleton.Neutral.forward1702
