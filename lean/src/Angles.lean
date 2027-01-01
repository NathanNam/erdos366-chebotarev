import BT78Finish

namespace Erdos366.ShadowAngles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.ShadowGate

def mid (J : Sector) := tan ((arctan J.lo + arctan J.hi) / 2)
def rot (c u : ℝ) := (c+u)/(1-c*u)
def InBand (J : Sector) (η : ℝ) := J.hi - J.lo ≤ η/8

theorem mid_angle (J : Sector) :
    arctan (mid J) = (arctan J.lo + arctan J.hi)/2 := by
  apply arctan_tan <;>
    linarith [(arctan_mem_Ioo J.lo).1,(arctan_mem_Ioo J.lo).2,
      (arctan_mem_Ioo J.hi).1,(arctan_mem_Ioo J.hi).2]

theorem mid_inside (J : Sector) : mid J ∈ J := by
  have h := arctan_mono J.lt.le
  rw [Sector.mem_iff,← arctan_le_arctan_iff,← arctan_le_arctan_iff (x := mid J),mid_angle]
  constructor <;> linarith

theorem distortion {c u η : ℝ} (hc : |c| ≤ 1/16) (hu : |u| ≤ 2*η)
    (hη : 0 < η) (hl : η ≤ 1/64) :
    c*u < 1 ∧ |rot c u - (c+u)| ≤ η/32 := by
  have h₁ : |c*u| ≤ η/8 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hc hu (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/16)]
  have h₂ : 3/4 ≤ 1-c*u := by linarith [(le_abs_self _).trans h₁]
  have h₃ : |c+u| ≤ 1/8 := by linarith [abs_add_le c u]
  have hp : 0 < 1-c*u := by linarith
  refine ⟨by linarith,?_⟩
  rw [rot,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have h := mul_le_mul h₃ h₁ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/8)
  rw [← abs_mul] at h
  convert le_trans h (show (1:ℝ)/8 * (η/8) ≤ η/32 * (1-c*u) by
    linarith [mul_le_mul_of_nonneg_left h₂ hη.le]) using 2
  ring

def Child (η z : ℝ) (J K : Sector) :=
  arctan K.lo = (arctan J.lo + arctan J.hi)/2 + arctan (z-η^2/2) ∧
  arctan K.hi = (arctan J.lo + arctan J.hi)/2 + arctan (z+η^2/2)

theorem child {J : Sector} {η z : ℝ} (hc : |mid J| ≤ 1/16) (hz : |z| = η)
    (hη : 0 < η) (hl : η ≤ 1/64) :
    ∃ K : Sector, Child η z J K ∧ InBand K η ∧
      ∀ w ∈ K, |w - (mid J + z)| ≤ η/16 := by
  have a : η^2/2 ≤ η/32 := by nlinarith
  have b : |η^2/2| ≤ η/32 := by rwa [abs_of_nonneg (by positivity)]
  have ll : |z-η^2/2| ≤ 2*η := by linarith [abs_sub z (η^2/2)]
  have rr : |z+η^2/2| ≤ 2*η := by linarith [abs_add_le z (η^2/2)]
  obtain ⟨l,le⟩ := distortion hc ll hη hl
  obtain ⟨r,re⟩ := distortion hc rr hη hl
  have h : rot (mid J) (z-η^2/2) < rot (mid J) (z+η^2/2) := by
    rw [← arctan_lt_arctan_iff,rot,rot,← arctan_add l,← arctan_add r,add_lt_add_iff_left,
      arctan_lt_arctan_iff]
    nlinarith
  let K : Sector := ⟨_,_,h⟩
  have lower : mid J + z - η/16 ≤ K.lo := by
    dsimp only [K]
    linarith [(abs_le.mp le).1]
  have upper : K.hi ≤ mid J + z + η/16 := by
    dsimp only [K]
    linarith [(abs_le.mp re).2]
  refine ⟨K,?_,by unfold InBand;linarith,fun w hw => ?_⟩
  · unfold Child
    dsimp only [K,rot]
    rw [← arctan_add l,← arctan_add r,mid_angle]
    exact ⟨rfl,rfl⟩
  · obtain ⟨hw₁,hw₂⟩ := Sector.mem_iff.mp hw
    exact abs_le.mpr ⟨by linarith,by linarith⟩

def ambient : Sector := ⟨-1,1,by norm_num⟩

theorem near {J : Sector} {η : ℝ} (h : InBand J η) {w : ℝ} (hw : w ∈ J) :
    mid J - η/8 ≤ w ∧ w ≤ mid J + η/8 := by
  obtain ⟨a,b⟩ := Sector.mem_iff.mp hw
  obtain ⟨c,d⟩ := Sector.mem_iff.mp (mid_inside J)
  unfold InBand at h
  constructor <;> linarith

theorem shares {B C J : Sector} {η : ℝ} (hη : 0 < η) (hj : InBand J η)
    (l : ∀ w ∈ B, |w - (mid J + -η)| ≤ η/16)
    (r : ∀ w ∈ C, |w - (mid J + η)| ≤ η/16) :
    Shares B C J := by
  have bl := (abs_le.mp (l B.hi (Sector.mem_iff.mpr ⟨B.lt.le,le_rfl⟩))).2
  have cr := (abs_le.mp (r C.lo (Sector.mem_iff.mpr ⟨le_rfl,C.lt.le⟩))).1
  have jl := (near hj (Sector.mem_iff.mpr ⟨le_rfl,J.lt.le⟩)).1
  have jr := (near hj (Sector.mem_iff.mpr ⟨J.lt.le,le_rfl⟩)).2
  refine ⟨by linarith,by linarith,?_⟩
  intro x hx y hy z hz
  obtain ⟨xl,xr⟩ := abs_le.mp (l x hx)
  obtain ⟨yl,yr⟩ := near hj hy
  obtain ⟨zl,zr⟩ := abs_le.mp (r z hz)
  have hp : 0 < z-x := by linarith
  constructor <;> apply (le_div_iff₀ hp).mpr <;> linarith

variable {β : Type}

def Matches (η : ℝ) : Tree β Unit → Tree β Unit → Prop
  | .leaf _ x, .leaf _ y => x = y
  | .node _ _ l r, .node J _ a b =>
    Child η (-η) J (rootSector a) ∧ Child η η J (rootSector b) ∧
      Matches η l a ∧ Matches η r b
  | _, _ => False

theorem descend {J K : Sector} {η z : ℝ} (hη : 0 < η) (hz : |z| = η)
    (e : ∀ w ∈ K, |w - (mid J + z)| ≤ η/16)
    {n m : ℕ} (hn : n + 1 ≤ m)
    (b : |mid J| + 2 * (m:ℝ) * η ≤ 1/16) :
    |mid K| + 2 * (n:ℝ) * η ≤ 1/16 := by
  have h₁ : (n:ℝ) + 1 ≤ m := by exact_mod_cast hn
  have h₂ := abs_sub_abs_le_abs_sub (mid K) (mid J + z)
  linarith [e _ (mid_inside K), abs_add_le (mid J) z,mul_le_mul_of_nonneg_right h₁ hη.le]

theorem lay {η : ℝ} (hη : 0 < η) (hl : η ≤ 1/64)
    (t : Tree β Unit) (J : Sector) (hj : InBand J η)
    (b : |mid J| + 2 * (depth t:ℝ) * η ≤ 1/16) :
    ∃ u, rootSector u = J ∧ depth u = depth t ∧ Ordered ambient u ∧ Matches η t u := by
  induction t generalizing J with
  | leaf _ x =>
    have h : |mid J| ≤ 1/16 := by simpa [depth] using b
    refine ⟨.leaf J x,rfl,rfl,?_,by simp [Matches]⟩
    rw [Ordered,Sector.le_iff]
    have jl := (near hj (Sector.mem_iff.mpr ⟨le_rfl,J.lt.le⟩)).1
    have jr := (near hj (Sector.mem_iff.mpr ⟨J.lt.le,le_rfl⟩)).2
    dsimp only [ambient]
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
  | node I m l r il ir =>
    have h : |mid J| ≤ 1/16 := le_trans (le_add_of_nonneg_right (by positivity)) b
    have zn : |-η| = η := by rw [abs_neg,abs_of_pos hη]
    obtain ⟨B,bl,bb,bp⟩ := child h zn hη hl
    obtain ⟨C,cr,cb,cp⟩ := child h (abs_of_pos hη) hη hl
    have v := descend hη zn bp (show depth l + 1 ≤ depth (.node I m l r) by
      rw [depth];exact Nat.succ_le_succ (le_max_left _ _)) b
    have w := descend hη (abs_of_pos hη) cp (show depth r + 1 ≤ depth (.node I m l r) by
      rw [depth];exact Nat.succ_le_succ (le_max_right _ _)) b
    obtain ⟨a,ha,da,oa,ma⟩ := il B bb v
    obtain ⟨d,hd,dd,od,md⟩ := ir C cb w
    refine ⟨.node J m a d,rfl,by simp [depth,da,dd],?_,?_⟩
    · rw [Ordered,ha,hd]
      refine ⟨?_,shares hη hj bp cp,oa,od⟩
      rw [Sector.le_iff]
      have jl := (near hj (Sector.mem_iff.mpr ⟨le_rfl,J.lt.le⟩)).1
      have jr := (near hj (Sector.mem_iff.mpr ⟨J.lt.le,le_rfl⟩)).2
      dsimp only [ambient]
      constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
    · rw [Matches,ha,hd]
      exact ⟨bl,cr,ma,md⟩

/-- Uniform in the shape and in all labels. Each root sector and each
pair of child sectors has the exact prescribed local angular endpoints. -/
theorem realize (D : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ t : Tree β Unit, depth t ≤ D →
       ∃ u, Erdos366.RawPacket.Centered (radius G) (rootSector u) ∧
         depth u = depth t ∧ Ordered ambient u ∧ Matches (exp (-((log G)^4))) t u := by
  have top : Tendsto (fun G : ℕ => (log G)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp log_top
  have bot : Tendsto (fun G : ℕ => exp (-((log G)^4))) atTop (nhds 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp top)
  filter_upwards [bot.eventually (ge_mem_nhds (show (0:ℝ) < 1/64 by norm_num)),
    bot.eventually (ge_mem_nhds (show (0:ℝ) < 1/(32*((D:ℝ)+1)) by positivity))] with G hl hd
  intro t ht
  let η := exp (-((log G)^4))
  have hη : 0 < η := exp_pos _
  change η ≤ 1/64 at hl
  change η ≤ 1/(32*((D:ℝ)+1)) at hd
  have hr : 0 < radius G := by unfold radius; positivity
  let J : Sector := ⟨-radius G,radius G,by linarith⟩
  have hJ : InBand J η := by
    change η^2/2 - -(η^2/2) ≤ η/8
    nlinarith
  have zero : mid J = 0 := by simp [mid,J,arctan_neg]
  have c : |mid J| + 2 * (depth t:ℝ) * η ≤ 1/16 := by
    rw [zero,abs_zero]
    have hd' := (le_div_iff₀ (by positivity)).mp hd
    have hdn : (depth t:ℝ) ≤ D := by exact_mod_cast ht
    linarith [mul_le_mul_of_nonneg_right hdn hη.le]
  obtain ⟨u,hu,du,ou,mu⟩ := lay hη hl t J hJ c
  exact ⟨u,by rw [hu];exact ⟨rfl,rfl⟩,du,ou,mu⟩

end
end Erdos366.ShadowAngles
