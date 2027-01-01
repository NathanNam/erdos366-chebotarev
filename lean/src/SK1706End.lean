import SK1706Install
import SK1692End
import SK1690Column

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
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

open Erdos366.SourceCost Erdos366.Paths
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z₀ C shape current G)
  (t : List (Move1493Wide d G cap)) (j : Fin (G^2))
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

variable {I : Type} [Fintype I] (ι : I → Alphabet d)

theorem supplied1706 (ht : t.length < G) (hd : 40*depth shape ≤ G) (hκ : 0 < κ)
    (hcur : ∀ {n₀ : ℕ} (p : Plan d n₀), p.current = current → currentBands d p)
    (H : ℝ) (hH : 0 ≤ H) (hU : H ≤ (G:ℝ)^300 / 3^depth r.tree) :
    let q := schedule1530 d sys p₀ pr cap Z₀ C shape current r t j
    let V := restrictTo d q.p ι
    let W := newer1694 d r.B r.t ⟨t.length,ht⟩ κ hκ
    let J := max 1 (Fintype.card L)
    let body := liveCell1552 d sys p₀ pr cap Z₀ C shape current r t j
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ ∀ r' s : ℕ, J+N-1 ≤ r' → r' < s → N ≤ v.resPrime.val^(s-r') →
    (∀ m, (W (j,m)).hi*H ≤ top v.resPrime N r' s) ∧
    ∀ (P : (Fin q.p.A × I) → Read Z.series (fun _ => V.env))
      (R : Read Z.series (fun _ => V.env)),
    (∀ x, (P x).Realizes (fun k =>
      ((body x.1 (ι x.2)).body (Z.series.lab k)).comap (fun y => y x))) →
    (∀ x, P x ≤ R) → V.markers.read Z ≤ R →
    ∀ (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (a : ℕ), 1 ≤ a →
      ∀ c : I, active185 d g (middle1567 d m) a (ι c) →
      ∀ (α : Fin q.p.A) (b : Fin (batch G)),
        jet1559 V Z g a r' s (W (j,m)) H (V.value α b c) ≤ R ∧
        jet1559 V Z g a r' s (W (j,m)) H (signal V α b (ident1615 E I c)) ≤ R := by
  intro q V W J body
  let X := Fin q.p.A × I
  let F (x : X) : V.Ω → (body x.1 (ι x.2)).Y := fun y => y x
  have hf (x : X) : V.env.Local (body x.1 (ι x.2)).B (F x) := fun _ _ _ e => e x
  obtain ⟨small,pad⟩ := fit_padding (by omega : 0 < G) r.ready.1 hd
  have down : Downward G r.tree d.depth :=
    down_tree r.aligned r.centered r.ord r.sep r.all (fun l => congrFun r.level l)
       small (by rw [r.dep];exact pad)
  have cover := covers1706 d sys p₀ pr cap Z₀ C shape current r t j ht hκ hcur
  obtain ⟨n,hn,budget⟩ := precision v.resPrime 0 (fun m => (W (j,m)).hi*H)
  have readings : ∀ᶠ N : ℕ in atTop, ∀ (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (a : Fin (J+1))
      (x : X), active185 d g (middle1567 d m) a.val (ι x.2) →
      ∀ r' s : ℕ, J+N-1 ≤ r' → r' < s → N ≤ v.resPrime.val^(s-r') →
      ∀ P R : Read Z.series (fun _ => V.env),
      P.Realizes (fun k => ((body x.1 (ι x.2)).body (Z.series.lab k)).comap (F x)) →
      P ≤ R → V.markers.read Z ≤ R →
      ∀ b, jet1559 V Z g a.val r' s (W (j,m)) H (V.value x.1 b x.2) ≤ R := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun m =>
      eventually_all.mpr fun a => eventually_all.mpr fun x => ?_
    by_cases h : active185 d g (middle1567 d m) a.val (ι x.2)
    · obtain ⟨w,B,hk,hs,hc⟩ := cover g m a.val (x.1,ι x.2) h
      have step := joint1692 d Z g (body x.1 (ι x.2)) q.p ι x.1 x.2 (F x) (hf x) rfl rfl
          (fun _ _ _ => rfl) (fun _ _ => rfl) r.ord r.labels₀ down (W (j,m)) w B H
          a.val hκ hH hU hk hs hc
      exact step.mono fun N t₀ _ r' s hm hs' hms => (t₀.2 r' s hm hs' hms).2
    · exact Eventually.of_forall fun _ u => (h u).elim
  filter_upwards [eventually_ge_atTop n,readings] with N hN hread
  refine ⟨hn.trans hN,?_⟩
  intro r' s hr hs hms
  have ht' := ((budget N hN r').2 s hms).2
  refine ⟨ht',?_⟩
  intro P R hP hle hmarker g m a ha c hc α b
  obtain ⟨_,_,hlo,hhi,_⟩ := cover g m a (α,ι c) hc
  have hbound : a ≤ J := hlo.trans hhi
  have raw (β : Fin q.p.A) : jet1559 V Z g a r' s (W (j,m)) H (V.value β b c) ≤ R :=
    hread g m ⟨a,Nat.lt_succ_of_le hbound⟩ (β,c) hc r' s hr hs hms
      (P (β,c)) R (hP _) (hle _) hmarker b
  exact ⟨raw α,filler1690 V b c α hκ ha (hn.trans hN)
    ((Nat.sub_le_sub_right (Nat.add_le_add_right hbound N) 1).trans hr)
    hs (W (j,m)).pos hH (ht' m) R raw⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supplied1706
