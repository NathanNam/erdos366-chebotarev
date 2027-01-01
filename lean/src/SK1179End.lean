import SK1162Tests
import OAI.NumberTheory.Beal.WindowPrice.Unmask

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


open scoped BigOperators
open Finset WindowPrice Asymptotic
set_option maxHeartbeats 4000000
set_option maxRecDepth 68000

/- Sector geometry as in WindowPrice/Reduce, with fresh names. -/
def gaps1179 (I J : Sector) : ℕ :=
  (if J.lo = I.lo then 0 else 1) + if J.hi = I.hi then 0 else 1

lemma grow1179 {I J : Sector} (h : J ≤ I) (hne : J ≠ I) :
    ∃ J' T : Sector, J'.Bisect J T ∧ J' ≤ I ∧ gaps1179 I J' < gaps1179 I J := by
  obtain ⟨hl, hu⟩ := Sector.le_iff.mp h
  rcases hl.eq_or_lt with he | hlt
  · have hlt : J.hi < I.hi := hu.lt_of_ne (fun e => hne (Sector.ext he.symm e))
    obtain ⟨T, ht⟩ := Sector.split_of_left he hlt
    exact ⟨I, T, .inl ht, le_rfl, by simp [gaps1179, he, hlt.ne]⟩
  · let J' : Sector := ⟨I.lo, J.hi, hlt.trans J.lt⟩
    obtain ⟨T, ht⟩ := Sector.split_of_right (I := J') hlt rfl
    exact ⟨J', T, .inr ht, Sector.le_iff.mpr ⟨le_rfl, hu⟩,
      by simp [J', gaps1179, hlt.ne']⟩


variable {X G : Type} [Fintype X] [Nonempty X] {A : Env X}
    [Fintype G] [AddCommGroup G] {I J : Sector} {t : ℝ}

theorem splice1179 {f : X → G} (hf : A.Typed I f) (hle : J ≤ I) (ht : 0 ≤ t) :
    ∃ (Y : Type) (fy : Fintype Y) (ny : Nonempty Y) (B : Env Y) (p : Y → X) (g : Y → G),
      letI := fy
      letI := ny
      B.Local A p ∧ B.Typed I g ∧
      (∀ q : X → ℝ, (𝔼 y, q (p y)) = 𝔼 x, q x) ∧
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (R : Read L (fun _ => A)),
      ((R.comap (fun _ => p) : Read L (fun _ => B)) ⊔
        Read.tap (up t) (fun _ => g)).cost =
        (R ⊔ (Probe.mask (I:=I) (X:=fun _ => G) J 0 (up t)).read (fun _ => f)).cost +
          const u ((I.mass - J.mass) * t * Real.log (Nat.card G)) := by
  induction h : gaps1179 I J using Nat.strong_induction_on generalizing X J with
  | _ k ih =>
    by_cases he : J = I
    · subst J
      refine ⟨X,inferInstance,inferInstance,A,id,f,Env.local_id,hf,fun q => rfl,?_⟩
      intro ι u L R
      rw [Read.comap_id,Probe.mask_self,Probe.read_tap (.of_forall fun _ => hf)]
      simp
    obtain ⟨J',T,hs,hj,hg⟩ := grow1179 hle he
    let B₁ := A.prod (Env.atom T G)
    let y := fun z : X × G => f z.1 + z.2
    have hy : B₁.Typed I y := fun _ _ e => congrArg₂ _ (hf e.1) (e.2 (hs.right_le.trans hj))
    obtain ⟨Y,fy,ny,B,p,g,hl,hty,hu,hc⟩ := ih _ (h ▸ hg : gaps1179 I J' < k) hy hj rfl
    let _ := fy
    have : Nonempty Y := ny
    refine ⟨Y,fy,ny,B,Prod.fst ∘ p,g,Env.local_fst.comp hl,hty,?_,?_⟩
    · intro q
      refine (hu (fun z : X × G => q z.1)).trans ?_
      rw [← univ_product_univ,expect_product]
      simp
    intro ι u L R
    have h₁ := grow_mask R hf hs hj ht
    have h₂ := hc (R.left (fun _ => Env.atom T G))
    have hloc : ∀ᶠ _ in u.toFilter, B₁.Local A Prod.fst := .of_forall fun _ => Env.local_fst
    have hp : ∀ᶠ _ in u.toFilter, B.Local B₁ p := .of_forall fun _ => hl
    have hm : J'.mass = J.mass + T.mass :=
      hs.elim (fun q => q.mass) fun q => q.mass.trans (add_comm ..)
    unfold Read.left at h₂
    rw [Read.comap_comap hloc hp] at h₂
    refine h₂.trans ?_
    have sum : T.mass * t * Real.log (Nat.card G) +
        (I.mass - J'.mass) * t * Real.log (Nat.card G) =
          (I.mass - J.mass) * t * Real.log (Nat.card G) := by rw [hm]; ring
    exact (congrArg (fun q => q + const u ((I.mass - J'.mass) * t * Real.log (Nat.card G))) h₁).trans
      (by rw [add_assoc,← map_add,sum])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gaps1179
#print axioms Erdos366.Skeleton.Neutral.grow1179
#print axioms Erdos366.Skeleton.Neutral.splice1179
