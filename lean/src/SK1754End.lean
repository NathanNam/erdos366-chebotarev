import SK1754Tree
import SK1751End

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


open Real Erdos366.QuotientTerm Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate (radius)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
variable {η a b D : ℝ}
open Global366.GainLink.Packet

theorem leaf1754 {β : Type} (tag : β → Sector) (u : Tree β Unit) (h : labels tag u)
    (B : ℝ) (hl : Leaves (fun J _ => B ≤ J.mass) u) :
    ∀ l, occurs l u → B ≤ (tag l).mass := by
  induction u with
  | leaf I n =>
    intro x hx
    change n = x at hx
    subst x
    rw [← (show I = tag n from h)]
    exact hl
  | node _ _ _ _ a b =>
    intro x hx
    exact Or.elim hx (a h.1 hl.1 x) (b h.2 hl.2 x)

theorem ratio1754 {β : Type} (tag : β → Sector) {t u : Tree β Unit}
    (h : labels tag u) (m : Matches (exp (-((log G)^4))) t u)
    (cen : Erdos366.RawPacket.Centered (radius G) (rootSector u)) (l : β) (occ : occurs l u)
    (hs : 2*exp (-((log G)^4))*((depth t:ℝ)+1) ≤ 1) :
    |(tag l).mass / (rootSector u).mass - 1| ≤ 4*exp (-((log G)^4))*((depth t:ℝ)+1) := by
  let e := exp (-((log G)^4))
  let y := 2*e*((depth t:ℝ)+1)
  have he : 0 < e := exp_pos _
  have le : e ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hy : 2*e ≤ y := le_mul_of_one_le_right (by positivity) (by simp)
  have w : radius G ≤ 2*e := by change e^2/2 ≤ _; nlinarith
  have hr : 0 < radius G := by unfold radius; positivity
  have low := arc1754 (a:=-(radius G)) (b:=radius G) (neg_le_neg (w.trans hy))
    (w.trans hy) (by linarith) hs
  have start : arcGood1754 (radius G) y (2*e) (rootSector u) := by
    unfold arcGood1754
    rw [cen.1,cen.2]
    refine ⟨?_,(arctan_le_self hr.le).trans w,?_⟩
    · rw [arctan_neg]; exact neg_le_neg ((arctan_le_self hr.le).trans w)
    · rw [show 2*radius G = radius G - -radius G by ring]
      exact low
  have all := branches1754 he le hs hy cen m start (by change 2*e+2*e*(depth t:ℝ) ≤ y; unfold y; linarith)
  have left := leaf1754 tag u h _ all l occ
  have right := readMass1527 u tag h _ (Erdos366.LiteralGate.leaf_mass m cen) l occ
  have l₁ := (le_div_iff₀ (rootSector u).mass_pos).mpr left
  have h₁ := (div_le_one (rootSector u).mass_pos).mpr right
  change |(tag l).mass / (rootSector u).mass - 1| ≤ 4*e*((depth t:ℝ)+1)
  have scale : 4*e*((depth t:ℝ)+1) = 2*y := by unfold y; ring
  rw [scale,abs_le]
  constructor
  · nlinarith only [l₁,sq_nonneg y]
  · linarith only [h₁,hy,he]

theorem small1754 (n m : ℕ) (bump : ∀ A : ℝ, ∀ᶠ G : ℕ in atTop,
    3*Erdos366.MomentProof.bump (log G) ≤ (G:ℝ)^(-A)) :
    ∀ᶠ G : ℕ in atTop,
      2*exp (-((log G)^4))*((n:ℝ)+1) ≤ 1 ∧
      4*exp (-((log G)^4))*((n:ℝ)+1) ≤ tiny m G := by
  filter_upwards [bump (↑(m+1:ℕ)), Erdos366.LeafScale.log_top.eventually
    (eventually_ge_atTop (1:ℝ)), (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (4*((n:ℝ)+1)))] with G hb hl hg
  have g : 1 ≤ (G:ℝ) := by linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  have step : exp (-((log G)^4)) ≤ Erdos366.MomentProof.bump (log G) := by
    unfold Erdos366.MomentProof.bump
    have h₂ : 1 ≤ (log G)^2 := one_le_pow₀ hl
    apply exp_le_exp.mpr
    nlinarith [sq_nonneg ((log G)^2-1)]
  have upper : 4*exp (-((log G)^4))*((n:ℝ)+1) ≤ tiny m G := by
    calc
      _ = exp (-((log G)^4)) * (4*((n:ℝ)+1)) := by ring
      _ ≤ (3*Erdos366.MomentProof.bump (log G))*G := mul_le_mul
        (by linarith [exp_pos (-((log G)^4))]) hg (by positivity)
        (by unfold Erdos366.MomentProof.bump; positivity)
      _ ≤ (G:ℝ)^(-((m+1:ℕ):ℝ)) * G := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = tiny m G := by
        rw [Real.rpow_neg (Nat.cast_nonneg G),Real.rpow_natCast,pow_succ,tiny]
        have h₀ : 0 < (G:ℝ) := zero_lt_one.trans_le g
        field_simp
  have u : tiny m G ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ g) |>.trans (by norm_num)
  exact ⟨by linarith only [u,upper],upper⟩

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

omit [IsGalois ℚ E] in
theorem tags1754 (current : ↥(D₀).positiveMass → Labels E L)
    (bump : ∀ A : ℝ, ∀ᶠ G : ℕ in atTop, 3*Erdos366.MomentProof.bump (log G) ≤ (G:ℝ)^(-A)) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop,
      ∀ (r : Run1530 D₀ sys p₀ pr cap Z C shape current G)
        (t : List (Move1493Wide D₀ G cap)) (j : Fin (G^2)),
      let q := separated1598 d (retain1595 d Y₀ (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p)
      ∀ l, |(q.tag l).mass / q.out.mass - 1| ≤ tiny m G := by
  filter_upwards [small1754 (depth shape) m bump] with G e r t j q l
  exact (ratio1754 r.tag r.labels₀ r.aligned r.centered l (r.all l) e.1).trans e.2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.leaf1754
#print axioms Erdos366.Skeleton.Neutral.ratio1754
#print axioms Erdos366.Skeleton.Neutral.small1754
#print axioms Erdos366.Skeleton.Neutral.tags1754
