import SK1692Joint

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


open Global366.GainLink.Packet
open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.DriftGate Erdos366.QuotientTerm Erdos366.CoordinateGate Erdos366.MarkerGate
open Erdos366.RingGate Erdos366.Product
open MeasureTheory Set
open scoped NumberField BigOperators
set_option maxHeartbeats 620000
set_option maxRecDepth 18000

open Erdos366.SourceCost Erdos366.Paths
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z₀ C shape current G)
  (t : List (Move1493Wide d G cap)) (j : Fin (G^2))
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

variable {I : Type} [Fintype I] (ι : I → Alphabet d)

theorem supply1692 (hg : 0 < G) (hd : 40*depth shape ≤ G) (hκ : 0 < κ) :
    let q := schedule1530 d sys p₀ pr cap Z₀ C shape current r t j
    let b := liveCell1552 d sys p₀ pr cap Z₀ C shape current r t j
    ∃ P : (Fin q.p.A × I) → Read Z.series (fun _ => (restrictTo d q.p ι).env),
    (∀ x, (P x).Realizes (fun i =>
      ((b x.1 (ι x.2)).body (Z.series.lab i)).comap (fun u => u x))) ∧
    ∀ {J : Type} [Finite J] (g : J → Gal(E/ℚ)) (D : J → Band)
      (k : J → ℕ) (active : J → Fin q.p.A × I → Prop)
      (H : ℝ), 0 ≤ H → H ≤ (G:ℝ)^300 / 3^depth r.tree →
    (∀ i x, active i x → ∃ (w : L → ℕ) (B : L → Band),
      k i ≤ Erdos366.CoordinateGate.total w r.tree ∧
      Erdos366.CoordinateGate.total w r.tree ≤ max 1 (Fintype.card L) ∧
      ∀ l, 0 < w l → physical1576 d (g i) q.p x.1 (ι x.2) l (B l) ∧
        Icc ((D i).lo*κ) ((D i).hi*κ) ⊆ Icc (B l).lo (B l).hi ∧ w l = 1) →
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ ∀ m s : ℕ,
    max 1 (Fintype.card L) + N - 1 ≤ m → m < s → N ≤ v.resPrime.val^(s-m) →
    (∀ i, (D i).hi*H ≤ top v.resPrime N m s) ∧
    ∀ R : Read Z.series (fun _ => (restrictTo d q.p ι).env),
    (∀ x, P x ≤ R) → (restrictTo d q.p ι).markers.read Z ≤ R →
    ∀ i x, active i x → ∀ h, jet1559 (restrictTo d q.p ι) Z (g i) (k i) m s (D i) H
      ((restrictTo d q.p ι).value x.1 h x.2) ≤ R := by
  intro q b
  let V := Fin q.p.A × I
  let F (x : V) : (restrictTo d q.p ι).Ω → (b x.1 (ι x.2)).Y := fun u => u x
  have hf (x : V) : (restrictTo d q.p ι).env.Local (b x.1 (ι x.2)).B (F x) :=
    fun _ _ _ e => e x
  obtain ⟨small,pad⟩ := fit_padding hg r.ready.1 hd
  have down : Downward G r.tree d.depth :=
    down_tree r.aligned r.centered r.ord r.sep r.all (fun l => congrFun r.level l)
       small (by rw [r.dep];exact pad)
  choose P hP using fun x : V =>
    realize1576 Z (hf x) (account_of_formed (b x.1 (ι x.2)).valid)
  refine ⟨P,hP,?_⟩
  intro J fin g D k active H hH hU cover
  obtain ⟨n,hn,budget⟩ := precision v.resPrime 0 (fun i => (D i).hi*H)
  have readings : ∀ᶠ N : ℕ in atTop, ∀ (i : J) (x : V), active i x →
      ∀ m s : ℕ, max 1 (Fintype.card L) + N - 1 ≤ m → m < s → N ≤ v.resPrime.val^(s-m) →
      ∀ R : Read Z.series (fun _ => (restrictTo d q.p ι).env),
      P x ≤ R → (restrictTo d q.p ι).markers.read Z ≤ R →
      ∀ h, jet1559 (restrictTo d q.p ι) Z (g i) (k i) m s (D i) H
        ((restrictTo d q.p ι).value x.1 h x.2) ≤ R := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro x
    by_cases h : active i x
    · obtain ⟨w,B,hk,hs,hc⟩ := cover i x h
      have step := joint1692 d Z (g i) (b x.1 (ι x.2)) q.p ι x.1 x.2 (F x) (hf x) rfl rfl
          (fun _ _ _ => rfl) (fun _ _ => rfl) r.ord r.labels₀ down (D i) w B H
          (k i) hκ hH hU hk hs hc
      exact step.mono fun N t₀ _ m s hm hs' hms R =>
        (t₀.2 m s hm hs' hms).2 (P x) R (hP x)
    · exact Eventually.of_forall fun _ u => (h u).elim
  filter_upwards [eventually_ge_atTop n,readings] with N hN hread
  refine ⟨hn.trans hN,?_⟩
  intro m s hm hs hms
  exact ⟨((budget N hN m).2 s hms).2,
    fun R hle hmark i x hx => hread i x hx m s hm hs hms R (hle x) hmark⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supply1692
