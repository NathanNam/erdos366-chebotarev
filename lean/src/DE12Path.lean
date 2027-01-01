import DE12Frames
import DE12Join

namespace Erdos366.Paths
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Erdos366.SourceCost Erdos366.UniformStep

open Erdos366.PacketCosts
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Module Erdos366.LinearGate Erdos366.DigitPrice Erdos366.ReturnGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.ShadowHeight
open Erdos366.WidthRange Erdos366.RawPacket Erdos366.RingGate
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate

open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open Erdos366.PacketFamily

open Erdos366.MarkerFee

open OAI.NumberTheory.Beal.Profile
open Erdos366.FreshGate (raw)
open scoped NumberField


open Erdos366.Phases Erdos366.GroupOrder
open Erdos366.RunFactors (Closing Singles Frame Sized Added Slot observe)
open Erdos366.SingleRuns
open Erdos366.RunFactors (Layout)
variable {β : Type} {G k e : ℕ}

variable [Fintype β] {K : Type} [Fintype K] [Nonempty K]
  {δ : 𝓞 E} {tag : β → Sector} {I : Sector} {tree : Tree β Unit}
  {C V : ℝ} {c : β → ℝ} {D n u : ℕ}

variable (B : Board β E G k e) (s : Signs G k) (j : Picks G)
  (F : Update G δ K tag I tree) (m : Factors B) (start : Frame G δ K tag I tree)
  {P : Supply B} {t : Fin (lengthOf B) → ℝ}

/-- The price at a level boundary uses exactly the prior installed markers. -/
def boundaryRead (t : Fin (lengthOf B) → ℝ) (c : β → ℝ)
    (order : List K) {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)]
    [∀ i, Module (𝓞 E) (W i)]
    (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] W i)
    (depths : Λ → ℝ) (l : List Λ) (i : ℕ) :=
  observe (frames B s F m start i) order φ depths l c
    (fun _ => (initial B s j i).map (Erdos366.Phases.shift t))

/-- A common prefix gives equality of the complete observation, including
the frame, for all mixed tests. Blank choices may be changed freely. -/
theorem same_read (s' : Signs G k) (j' : Picks G) (i : ℕ)
    (same : ∀ a : Fin G, a.val < i → s a = s' a ∧ (s a = 0 ∨ j a = j' a))
    (t : Fin (lengthOf B) → ℝ) (c : β → ℝ)
    (order : List K) {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)]
    [∀ i, Module (𝓞 E) (W i)]
    (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] W i)
    (depths : Λ → ℝ) (l : List Λ) :
    boundaryRead B s j F m start t c order φ depths l i =
    boundaryRead B s' j' F m start t c order φ depths l i := by
  unfold boundaryRead
  rw [prefix_lists B s j s' j' i same,prefix_frames B s F m start s' i
    (fun a ha => (same a ha).1)]

theorem history_all (H : Conditions B t C V n tag tree c) (M : Rates B P t m)
    (valid : ∀ w q, Added w q (F w q)) (init : Sized V start)
    (ht : Ordered I tree) (lab : labels tag tree) (hd : depth tree ≤ D)
    (center : Centered (Erdos366.ShadowGate.radius G) (rootSector tree))
    (lim : heightAt V (G * stride B) ≤ C*(G:ℝ)^u)
    (order : List K) (all : ∀ i, i ∈ order) (size : order.length = Fintype.card K)
    {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (𝓞 E) (W i)]
    (support : Set ℕ) (ext : ∀ i, P.p i ∉ support ∧ ∀ b, P.q i b ∉ support)
    (kind : ∀ i, Output E support (W i))
    (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] W i)
    (depths : Λ → ℝ) (hh : ∀ i, 0 ≤ depths i ∧ depths i ≤ testTop G) (l : List Λ) :
    ∃ f : ℕ → Erdos366.UniformStep.Stage E G, History C D n u (clock B s G) f ∧
      ∀ i ≤ G, f (clock B s i) = boundaryRead B s j F m start t c order φ depths l i := by
  apply chain_history _ _ (time_mono B s) rfl _ G le_rfl
  intro a
  let old := frames B s F m start a.val
  let band := fun _ : K => initial B s j a.val
  let g := fun r => observe (inside B s F m old a r) order φ depths l c
    (lists B (s a) a (j a) t band r)
  refine ⟨_,g,time_next B s a,rfl,?_,?_⟩
  · unfold boundaryRead
    rw [boundary,install]
    rfl
  · intro r hr
    let h : Steps B (s a) := ⟨r,hr⟩
    have link := valid (m a (s a) h) (inside B s F m old a r)
    have link' : Added (m a (s a) h) (inside B s F m old a r)
        (inside B s F m old a (r+1)) := by
      rw [show inside B s F m old a (r+1) = _ from update_at B s F m old a h]
      exact link
    have pre := frames_size B s F m start j valid H M init a.val a.isLt.le
    have sz := interior_size B s F m old a j valid H M pre r hr.le
    have total : clock B s a.val + r ≤ G * stride B := calc
      _ ≤ clock B s (a.val+1) := by rw [time_next]; exact Nat.add_le_add_left hr.le _
      _ ≤ clock B s G := time_mono B s a.isLt
      _ ≤ _ := time_limit B s G
    have cap : heightAt V (clock B s a.val+r) ≤ C*(G:ℝ)^u := by
      apply le_trans _ lim
      exact mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr total) _)
        (by linarith only [H.v1])
    have step := Erdos366.RunFactors.advance_test ht lab hd center H.pos
      ((M a (s a)).1 (j a) h) (layouts_at B s m a j H M K h) link'
      (Erdos366.RunFactors.enlarge_size sz cap) order all size support
      (outside B (s a) (P.p (s a)) (P.q (s a)) (ext (s a)).1 (ext (s a)).2 h)
      kind φ depths hh l
    change Move C D n u (g h.val) (g (h.val+1))
    dsimp only [g]
    rw [append_rule B (s a) a (j a) t band h]
    exact step


/-- Fixed choices before any test, path or accuracy requirement.
The choice on a frame may still depend on the *whole* family. -/
theorem instruments [IsGalois ℚ E] {v : FinPlace E} (L : ScaledModel v 0)
    (P : Supply B) {x : Fin (lengthOf B) → Fin (k+1) → ℝ}
    (pl : Erdos366.GroupOrder.Placed G B.J B.P B.R e x t)
    (hl : 4 ≤ Real.log G) (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (Real.log G)^8)
    (ht : Ordered I tree) (lab : labels tag tree) :
    ∃ (m : Factors B) (F : Update G δ K tag I tree),
      Rates B P t m ∧ (∀ w q, Added w q (F w q)) := by
  obtain ⟨m,M⟩ := shared_factors B P t pl (by linarith only [hl]) big
  have ex := fun (w : β → Multiplier E) (q : Frame G δ K tag I tree) =>
    Erdos366.RunFactors.add_frame L hl ht lab w q
  choose f hf using ex
  exact ⟨m,f,M,hf⟩

/-- All common paths of a fixed starting family. No stage list, local
layout, history, intermediate size estimate or test-dependent choice
enters as an assumption. The bound applies to every interval in the
resulting joint history, including those crossing level boundaries. -/
theorem path_comparison [IsGalois ℚ E] {v : FinPlace E} {L : ScaledModel v 0}
    {S : WindowPrice.System E} (repr : Represents S L)
    {C : ℝ} (hc : 1 ≤ C) (D n u d : ℕ) (A : ℝ) :
    ∀ᶠ G : ℕ in atTop,
    ∀ {β K : Type} [Fintype β] [Fintype K] [Nonempty K]
      {k e : ℕ} {δ : 𝓞 E} {tag : β → Sector} {I : Sector} {tree : Tree β Unit}
      {V : ℝ} {c : β → ℝ}
      (B : Board β E G k e) (P : Supply B)
      (x : Fin (lengthOf B) → Fin (k+1) → ℝ) (t : Fin (lengthOf B) → ℝ),
    G * stride B ≤ G^d → Ordered I tree → labels tag tree → depth tree ≤ D →
    Centered (Erdos366.ShadowGate.radius G) (rootSector tree) →
    (∀ i, 0 < c i) → (∀ i, |Real.log (c i)| ≤ (G:ℝ)/2) →
    (∀ i, (tag i).mass ≤ (rootSector tree).mass * C) →
    1 ≤ V → Real.log (fieldCost E) ≤ V → heightAt V (G * stride B) ≤ C*(G:ℝ)^u →
    top k (Real.log G) ≤ V → top k (Real.log G) ≤ C * Real.log G ^ n →
    B.C + 2 + Erdos366.RunFactors.budget E ≤ (Real.log G)^8 →
    Erdos366.GroupOrder.Placed G B.J B.P B.R e x t → Caps B C →
    ∃ (m : Factors B) (F : Update G δ K tag I tree),
      Rates B P t m ∧ (∀ w q, Added w q (F w q)) ∧
      ∀ start : Frame G δ K tag I tree, Sized V start →
      ∀ (s : Signs G k) (j : Picks G),
      (∀ i ≤ G, Sized (heightAt V (clock B s i)) (frames B s F m start i)) ∧
      ∀ (order : List K), (∀ i, i ∈ order) → order.length = Fintype.card K →
      ∀ {Λ : Type} {W : Λ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (𝓞 E) (W i)]
        (support : Set ℕ), (∀ i, P.p i ∉ support ∧ ∀ b, P.q i b ∉ support) →
        (∀ i, Output E support (W i)) →
      ∀ (φ : ∀ i, (K → Extension (batch G) δ) →ₗ[𝓞 E] W i)
        (depths : Λ → ℝ), (∀ i, 0 ≤ depths i ∧ depths i ≤ testTop G) → ∀ l : List Λ,
      ∃ f : ℕ → Erdos366.UniformStep.Stage E G, History C D n u (clock B s G) f ∧
        (∀ i ≤ G, f (clock B s i) = boundaryRead B s j F m start t c order φ depths l i) ∧
        ∀ i r : ℕ, i ≤ r → r ≤ clock B s G →
          max (price L (f i) - price L (f r)) 0 ≤ 9 / (2 * (G:ℝ)^A) := by
  filter_upwards [every_interval repr (zero_lt_one.trans_le hc) D n u d A,
    log_large 4, Filter.eventually_ge_atTop (2:ℕ)] with G loss hl hg
  intro β K _ _ _ k e δ tag I tree V c B P x t num ht lab hd center pos small mass
    one fixed lim tall poly big pl cap
  have H : Conditions B t C V n tag tree c :=
    ⟨by exact_mod_cast hg,hl,hc,cap,pos,small,mass,one,fixed,tall,poly,⟨x,pl.2.1⟩⟩
  obtain ⟨m,F,M,valid⟩ := instruments (δ:=δ) (K:=K) B L P pl hl big ht lab
  refine ⟨m,F,M,valid,?_⟩
  intro start init s j
  refine ⟨frames_size B s F m start j valid H M init,?_⟩
  intro order all size Λ W _ _ support ext kind φ depths hh l
  obtain ⟨f,h,b⟩ := history_all B s j F m start H M valid init ht lab hd center lim order
    all size support ext kind φ depths hh l
  exact ⟨f,h,b,loss _ ((time_limit B s G).trans num) f h⟩

end
end Erdos366.Paths
