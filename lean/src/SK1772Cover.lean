import SK1552End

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


open Erdos366.FixedTaps WindowPrice
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped NumberField BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {X V : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
  {v : FinPlace E} {κ : ℝ} {f : X → V} (q : Table E A I f) (Z : ScaledModel v κ)
  (p : Finset Sector) (d₀ : Sector → ℝ)
omit [IsGalois ℚ E]

def tile1772 (J : Sector) : Test E A :=
  if h : J ≤ I then Test.tap ⟨⟨I,J,h⟩,q.label,q.typed,q.modulus⟩ (d₀ J) else 0

def patch1772 : Test E A := ∑ J ∈ p, tile1772 q d₀ J

omit [Finite X] [Nonempty X] in
theorem tapList1772 : (patch1772 q p d₀).Taps := by
  rw [patch1772,Test.Taps,Test.all_sum]
  intro J _
  unfold tile1772
  split
  · exact Test.all_tap _ _ _
  · exact Test.all_zero _

theorem covered1772 (hp : I.Partition p) {P : Plane}
    (h : ∀ J ∈ p, ∀ r ∈ J, temp r P ≤ d₀ J) {s : ℝ} (hs : 0 ≤ s) :
    (Read.tap (s • P) (fun _ => f) : Read Z.series (fun _ => A)) ≤
      ((patch1772 q p d₀).scale s).read Z := by
  let : NeZero q.modulus := ⟨q.positive.ne'⟩
  obtain ⟨J₀,hj₀,_⟩ := hp.cover I.lo I.lo_mem
  have ne : p.Nonempty := ⟨J₀,hj₀⟩
  let M := fun J : Sector => (Probe.mask (I:=I) J 0 (up (s*d₀ J)) :
      Probe Z.series I (fun _ => ModO E q.modulus))
  have cover : Probe.tap (s • P) ≤ p.sup' ne M := by
    rw [Probe.le_partition hp]
    intro J hj
    refine le_trans ?_ (Probe.res_mono (hp.le hj) (Finset.le_sup' M hj))
    unfold M
    rw [Probe.res_tap _ (hp.le hj),Probe.res_mask _ _ (hp.le hj)]
    exact Probe.tap_mono fun r hr => by simpa using mul_le_mul_of_nonneg_left (h J hj r hr) hs
  rw [patch1772,map_sum,Test.read_sum]
  refine Read.le_iff.mpr ?_
  intro W w hw
  obtain ⟨ass,get⟩ := World.sees_finset_sup.mp hw
  let z : W.Val (fun _ => ModO E q.modulus) := fun i a => modO q.modulus (q.label (w i a))
  have top : W.Has (p.sup' ne M) z := by
    rw [World.has_sup']
    intro J hj
    have hJ := get J hj
    rw [tile1772,dite_eq_left (hp.le hj),Test.tap,Test.scale_run,Test.read_run,Cmd.read,Tap.read] at hJ
    change W.Sees (Read.tapMod ⟨I,J,hp.le hj⟩ (s*d₀ J) q.modulus q.label :
      Read Z.series (fun _ => A)) w at hJ
    rw [Read.tapMod_ne_zero] at hJ
    exact (World.sees_read (.of_forall fun _ => q.typed.post (modO q.modulus))).mp hJ |>.2
  refine World.sees_tap.mpr ⟨ass,(World.has_tap.mp (top.mono cover)).2.of_factors ?_⟩
  exact .of_forall fun _ _ _ eq => (q.kernel _ _).mp eq

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tile1772
#print axioms Erdos366.Skeleton.Neutral.patch1772
#print axioms Erdos366.Skeleton.Neutral.tapList1772
#print axioms Erdos366.Skeleton.Neutral.covered1772
