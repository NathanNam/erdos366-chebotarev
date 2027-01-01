import SK203Words
import SK203Rate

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
open Asymptotics
variable {Z : Type} [Fintype Z]

/-- The two constant-depth endpoints and the two directional sweeps.
The assumptions contain no bound at d itself. -/
def edges203 (G : ℕ) (H R e : ℝ) (d : Z → ℝ)
    (f : (Z → ℝ) → ℝ) (w : Z → ℝ) (c : ℝ) : Prop :=
  let μ := 𝔼 i, d i
  let lo : Z → ℝ := fun _ => μ-radius203 G H
  let hi : Z → ℝ := fun _ => μ+radius203 G H
  let L := d ⊔ lo
  let T := d ⊓ hi
  let F := linear203 w c
  f lo - F lo ≤ e ∧ F hi - f hi ≤ e ∧
  f L - f lo ≤ F L - F lo + R * (𝔼 i, (L i - lo i)) + e ∧
  f hi - f T ≤ F hi - F T + R * (𝔼 i, (hi i - T i)) + e

/-- A representation by actual word data may change at every node
and prefix of the selection tree. The numerical bounds must not. -/
def represented203 (G : ℕ) (H W R e y : ℝ) : Prop :=
  ∃ (I J Z : Type) (iI : Fintype I) (iJ : Fintype J) (iZ : Fintype Z),
    letI := iI
    letI := iJ
    letI := iZ
    Nonempty J ∧ Fintype.card I ≤ G ∧
    ∃ (a : I → J → ℝ) (word : Z ≃ (I → J)) (d w : Z → ℝ) (D c : ℝ)
      (f : (Z → ℝ) → ℝ),
    (∀ i j, 0 ≤ a i j ∧ a i j ≤ H) ∧
    (∀ z, d z = D + ∑ i, a i (word z i)) ∧
    (∀ z, w z ≤ W) ∧ Monotone f ∧ y = f d - linear203 w c d ∧ edges203 G H R e d f w c

theorem point203 {H W R e v : ℝ} (hg : 0 < G) (hH : 0 < H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (h : represented203 G H W R e v) : |v| ≤ budget203 G H W R e := by
  obtain ⟨I,J,Z,iI,iJ,iZ,hJ,hi,a,word,d,w,D,c,f,ha,hd,hw,hf,rfl,hl,hu,h₁,h₂⟩ := h
  let : Nonempty Z := ⟨word.symm (fun _ => Classical.choice hJ)⟩
  exact sweep203 hg hi hH a ha word d D hd f w c hW hR hw hf hl hu h₁ h₂

theorem tree203 (T : Level187 G) {H W R e : ℝ} (hg : 0 < G) (hH : 0 < H)
    (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hr : ∀ i, i ≤ G → ∀ s : T.T i, ∀ l : Fin (G^40),
      represented203 G H W R e (T.δ i s (l.val+1))) :
    Bound187 T (budget203 G H W R e) :=
  fun i h s l => point203 hg hH hW hR (hr i h s l)

theorem choose203 (T : ∀ g, Level187 g) {H : ℝ} (hH : 0 < H)
    {W R e b : ℕ → ℝ} (hg : ∀ᶠ g in atTop, 0 ≤ W g ∧ 0 ≤ R g)
    (h : ∀ᶠ g in atTop, ∀ i, i ≤ g → ∀ s : (T g).T i, ∀ l : Fin (g^40),
      represented203 g H (W g) (R g) (e g) ((T g).δ i s (l.val+1)))
    (hb : ∀ᶠ g in atTop, Basal187 (T g) (b g)) (hb₀ : Tendsto b atTop (𝓝 0))
    (he : Tendsto (fun g => e g / (g:ℝ)) atTop (𝓝 0))
    (p : ℕ) (hr : R =O[atTop] (fun g => (Real.log g)^p))
    (hw : W =O[atTop] (fun g => (g:ℝ)^100)) :
    ∃ s : ∀ g : ℕ, 0 < g → Choice187 (T g),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ g in atTop, ∀ h : 0 < g, Gap187 (T g) (s g h) ε := by
  refine levels187 T (A := fun g => budget203 g H (W g) (R g) (e g)) ?_
    hb (rate203 he (polylog203 p hr) hw) hb₀
  filter_upwards [h,hg,eventually_gt_atTop 0] with g ht hn hpos
  exact tree203 (T g) hpos hH hn.1 hn.2 ht

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.edges203
#print axioms Erdos366.Skeleton.Neutral.represented203
#print axioms Erdos366.Skeleton.Neutral.point203
#print axioms Erdos366.Skeleton.Neutral.tree203
#print axioms Erdos366.Skeleton.Neutral.choose203
