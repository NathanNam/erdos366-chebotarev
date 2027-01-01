import SK1889End
import SK1719End
import SK1700End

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


section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.UniformStep (width)
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 920000
set_option maxRecDepth 25000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem exposure1679Split (r : Run1883 d sys p₀ pr cap Z C shape current G)
    (hc : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p)
    (t : List (Move1493Wide d G cap)) (ht : t.length + 1 ≤ G) (j : Fin (G^2)) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    ∀ (x : Fin q.p.A × Alphabet d),
      (∑ l, both268 d q.p x.1 x.2 l) / (Module.finrank ℚ E:ℝ) =
        fills1679 r.B (t.length+1) / (Module.finrank ℚ E:ℝ) +
        ((∑ k : Fin (G-1), if k.val < t.length then activeMass1557 d (q.word x.1 k) else 0) + activeMass1557 d x.2) := by
  intro q x
  have hp : t.length < G := ht
  let w := word1509Wide d p₀ t q x
  let s := letter1518 d ∘ w
  let j₀ := picks1509Wide d t j
  let R := (initial r.B s j₀ (t.length+1)).map (Erdos366.Phases.shift r.t)
  have hrep : R.Perm (list1502 G q.p.κ₀ q.p.pos (now d q.p x.2) ++
      list1502 G 1 one_pos (q.p.old x.1)) := by
    exact r.represented t hp j x
  have columns (l : L) : both268 d q.p x.1 x.2 l = (R.map (mark1547 l)).sum := by
    rw [(hrep.map (mark1547 l)).sum_eq,List.map_append,List.sum_append,
      labels1547,labels1547,both268]
  have single (c : Alphabet d) :
      ((original1511 r.B (letter1518 d c)).map width).sum / (Module.finrank ℚ E:ℝ) =
        activeMass1557 d c := by
    have hmark := (r.translated c).map width
    rw [hmark.sum_eq,← allLeaves1575]
    simp_rw [labels1547]
    exact massActive1575 d q.p (hc q.p rfl) c
  simp_rw [columns]
  rw [allLeaves1575,history1679 r.B s j₀ r.t (t.length+1) ht,add_div,Finset.sum_div]
  apply congrArg (fun v : ℝ => fills1679 r.B (t.length+1) / (Module.finrank ℚ E:ℝ) + v)
  trans ∑ a : Fin G, if a.val < t.length+1 then activeMass1557 d (w a) else 0
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.val < t.length+1
    · rw [ite_eq_left ha,ite_eq_left ha]
      exact single (w a)
    rw [ite_eq_right ha,ite_eq_right ha,zero_div]
  exact putSum1679 (G:=G) ⟨t.length,hp⟩ (q.word x.1) x.2 (activeMass1557 d)

omit [IsGalois ℚ E] in
theorem terminal1679Split (r : Run1883 d sys p₀ pr cap Z C shape current G)
    (hc : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p)
    (t : List (Move1493Wide d G cap)) (ht : t.length + 1 ≤ G) (j : Fin (G^2)) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    let F := baseWidth1514 d pr p₀ G + fills1679 r.B (t.length+1) / (Module.finrank ℚ E:ℝ)
    ∀ (x : Fin q.p.A × Alphabet d),
      residual267 d q.p x.1 x.2 (reserveDepth d p₀ G) +
        (∑ l, both268 d q.p x.1 x.2 l) / (Module.finrank ℚ E:ℝ) =
          Real.log (scale1557 d p₀ t q F x) := by
  intro q F x
  have h := exposure1679Split d sys p₀ pr cap Z C shape current r hc t ht j x
  change (∑ l, both268 d q.p x.1 x.2 l) / (Module.finrank ℚ E:ℝ) =
    fills1679 r.B (t.length+1) / (Module.finrank ℚ E:ℝ) +
      ((∑ k : Fin (G-1), if k.val < t.length then activeMass1557 d (q.word x.1 k) else 0) +
        activeMass1557 d x.2) at h
  rw [logScale1557,zone1547,h]
  simp only [F,add_sub_cancel_left,add_assoc]

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.UniformStep (width)
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 920000
set_option maxRecDepth 25000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem column1679Split (seq : splitSequence E pr p₀) (K : ℝ)
    (hc : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z C shape current G),
    sharpRun1883 d sys p₀ pr cap Z C shape current K r →
    ∀ (t : List (Move1493Wide d G cap)), t.length + 1 ≤ G → ∀ (j : Fin (G^2)),
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    let F := baseWidth1514 d pr p₀ G + fills1679 r.B (t.length+1) / (Module.finrank ℚ E:ℝ)
    ∀ (b : Fin (batch G)) (σ : E →+* ℂ) (x : Fin q.p.A × Alphabet d) (y : (q.p.pkt x.1 x.2).Ω),
      ‖σ ((q.p.pkt x.1 x.2).value b y)‖ ≤
        scale1557 d p₀ t q F x * Real.exp ((G:ℝ)^(1/8:ℝ)) := by
  filter_upwards [column1558Split d sys p₀ pr cap Z C shape current seq K] with G hv r hk t ht j
  intro q F b σ x y
  have h := hv r hk t ht j x.1 x.2 y b σ
  have hi := terminal1679Split d sys p₀ pr cap Z C shape current r hc t ht j x
  rw [hi,Real.exp_add,Real.exp_log (posScale1557 d p₀ t q F x)] at h
  exact h

end

section
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Global366.GainLink.Packet
set_option maxRecDepth 16000

omit [IsGalois ℚ E] [Fintype L] in
theorem installed1687Split {k e : ℕ} (B : Board L E G k e) (s : Signs G k) (j : Picks G) (a : Fin G)
    {z : Bands B} (hz : z = requested1510 B (s a) a (j a) ∨ z = commonFills1510 B a)
    (m : ℕ) (ha : a.val < m) (hm : m ≤ G) :
    z ⊆ initial B s j m := by
  have full : ∀ n, a.val+1 ≤ n → n ≤ G → z ⊆ initial B s j n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _ r hr
      apply (install1510 B a s j).mem_iff.mpr
      rcases hz with rfl | rfl
      · exact List.mem_append.mpr (.inl hr)
      · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hr)))
    | succ n _ ih =>
      intro hu r hr
      exact (install1510 B ⟨n,hu⟩ s j).mem_iff.mpr
        (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (ih (by omega) hr)))))
  exact full m ha hm

open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))

theorem raw1687Split (ht : t.length + 1 ≤ G) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    ∀ (x : Fin q.p.A × Alphabet d),
    let s := letter1518 d ∘ word1509Wide d p₀ t q x
    let u := picks1509Wide d t j
    ∀ R ∈ (initial r.B s u (t.length+1)).map (Erdos366.Phases.shift r.t),
      ∃ J : Band, physical1576 d R.aut q.p x.1 x.2 R.leaf J ∧
        R.lo = J.lo ∧ R.hi = J.hi := by
  intro q x s u R hR
  have rep : ((initial r.B s u (t.length+1)).map (Erdos366.Phases.shift r.t)).Perm
      (list1502 G q.p.κ₀ q.p.pos (now d q.p x.2) ++ list1502 G 1 one_pos (q.p.old x.1)) :=
    r.represented t ht j x
  rcases List.mem_append.mp (rep.mem_iff.mp hR) with hr|hr
  · obtain ⟨⟨l,g,B⟩,hm,rfl⟩ := List.mem_map.mp hr
    exact ⟨B.scale q.p.κ₀ q.p.pos,.inl ⟨B,Finset.mem_toList.mp hm,rfl,rfl⟩,rfl,rfl⟩
  · obtain ⟨⟨l,g,B⟩,hm,rfl⟩ := List.mem_map.mp hr
    refine ⟨B,.inr (Finset.mem_toList.mp hm),?_,?_⟩
    · exact one_mul _
    · exact one_mul _

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
variable {κ : ℝ}

theorem primary1687Split (ht : t.length + 1 ≤ G) (hκ : 0 < κ) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    let a := position1580 (by omega : 0 < G)
    let v := picks1509Wide d t j ∘ a
    ∀ (x : Fin q.p.A × Alphabet d) (k : Fin (G-1)) (_hk : k.val < t.length) (m : Fin d.mesh.N)
      (l : L) (g : Gal(E/ℚ)) (J : Band),
      (l,g,J) ∈ now d q.p (col1557 d p₀ t q x (.inl k)) →
      J.lo ≤ (piece1567 d m).lo → (piece1567 d m).hi ≤ J.hi →
      let D := (piece1567 d m).scale _ (pos1579 d r.B r.t a v hκ (.inl k))
      ∃ U : Band, physical1576 d g q.p x.1 x.2 l U ∧
        Set.Icc (D.lo*κ) (D.hi*κ) ⊆ Set.Icc U.lo U.hi := by
  intro q a v x k hk m l g J mem lo hi D
  let s := letter1518 d ∘ word1509Wide d p₀ t q x
  let u := picks1509Wide d t j
  let c := Real.exp (r.t (site1512 r.B (v (.inl k)) (a (.inl k))) + offset1518 d)
  have cp : 0 < c := Real.exp_pos _
  have m0 : (l,g,J) ∈ now1512 d current (word1509Wide d p₀ t q x (a (.inl k))) := by
    rw [show a (.inl k) = position1580 (by omega : 0 < G) (.inl k) from rfl,letter1687 d p₀ t q ht x k hk]
    exact mem
  let R := entry1502 G c cp (l,g,J)
  have m1 : R ∈ (requested1510 r.B (s (a (.inl k))) (a (.inl k)) (u (a (.inl k)))).map
      (Erdos366.Phases.shift r.t) := by
    have perm := presentAt1512 d r.B (letter1518 d) r.t (v (.inl k)) current (offset1518 d)
      r.translated (a (.inl k)) (word1509Wide d p₀ t q x (a (.inl k)))
    exact perm.mem_iff.mpr (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr m0,rfl⟩)
  have ins := installed1687Split r.B s u (a (.inl k)) (.inl rfl) (t.length+1)
    (show k.val < t.length+1 by omega) ht
  have hr := List.map_subset (Erdos366.Phases.shift r.t) ins m1
  obtain ⟨U,hu,h₁,h₂⟩ := raw1687Split d sys p₀ pr cap Z C shape current r t j ht x R hr
  refine ⟨U,hu,Set.Icc_subset_Icc ?_ ?_⟩
  · rw [←h₁]
    change c * J.lo ≤ c / κ * (piece1567 d m).lo * κ
    rw [mul_right_comm,div_mul_cancel₀ _ hκ.ne']
    exact mul_le_mul_of_nonneg_left lo cp.le
  · rw [←h₂]
    change c / κ * (piece1567 d m).hi * κ ≤ c * J.hi
    rw [mul_right_comm,div_mul_cancel₀ _ hκ.ne']
    exact mul_le_mul_of_nonneg_left hi cp.le

theorem extra1687Split (ht : t.length + 1 ≤ G) (hκ : 0 < κ) (hc : 1 ≤ C) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    ∀ (x : Fin q.p.A × Alphabet d) (a : extra1577 r.B) (_ha : a.1.val < t.length+1),
      let D := auxiliary1579 r.B r.t hc r.caps hκ a
      let g := extraAut1577 r.B a
      ∃ (l : L) (U : Band), physical1576 d g q.p x.1 x.2 l U ∧
        Set.Icc (D.lo*κ) (D.hi*κ) ⊆ Set.Icc U.lo U.hi := by
  intro q x a ha D g
  let s := letter1518 d ∘ word1509Wide d p₀ t q x
  let u := picks1509Wide d t j
  have ins := installed1687Split r.B s u a.1 (.inr rfl) (t.length+1) ha ht
  let R := Erdos366.Phases.shift r.t (extraRaw1577 r.B a)
  have hm : R ∈ (initial r.B s u (t.length+1)).map (Erdos366.Phases.shift r.t) :=
    List.mem_map.mpr ⟨_,ins (extraMem1577 r.B a),rfl⟩
  obtain ⟨U,hu,h₁,h₂⟩ := raw1687Split d sys p₀ pr cap Z C shape current r t j ht x R hm
  refine ⟨R.leaf,U,hu,Set.Icc_subset_Icc ?_ ?_⟩
  · rw [←h₁]
    change R.lo ≤ κ⁻¹ * R.lo * κ
    rw [mul_right_comm,inv_mul_cancel₀ hκ.ne',one_mul]
  · rw [←h₂]
    change κ⁻¹ * R.hi * κ ≤ R.hi
    rw [mul_right_comm,inv_mul_cancel₀ hκ.ne',one_mul]

theorem covers1687Split (ht : t.length + 1 ≤ G) (hκ : 0 < κ) (hc : 1 ≤ C)
    (hcur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p)
    (M : slots1557 G → Rows d) (y : slots1557 G → Fin (Count d)) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    let a := position1580 (by omega : 0 < G)
    let v := picks1509Wide d t j ∘ a
    let D := physical1579 d r.B r.t a v hc r.caps hκ
    let o := height1569 (H:=extra1577 r.B) d M y
    ∀ (g : Gal(E/ℚ)) (i), i ∈ tests1569 d M y (extraAut1577 r.B) g →
    (match i with
      | .inl z => ∃ k : Fin (G-1), z.1 = .inl k ∧ k.val < t.length
      | .inr z => z.1.val < t.length+1) →
    ∀ x : Fin q.p.A × Alphabet d,
      (match i with
      | .inl l => active185 d g (middle1567 d l.2) (o g i) (col1557 d p₀ t q x l.1)
      | .inr _ => True) →
      ∃ (w : L → ℕ) (U : L → Band),
        o g i ≤ Erdos366.CoordinateGate.total w r.tree ∧ Erdos366.CoordinateGate.total w r.tree ≤ max 1 (Fintype.card L) ∧
        ∀ l, 0 < w l → physical1576 d g q.p x.1 x.2 l (U l) ∧
          Set.Icc ((D i).lo*κ) ((D i).hi*κ) ⊆ Set.Icc (U l).lo (U l).hi ∧ w l = 1 := by
  intro q a v D o g i hi inst x hx
  let Q := fun l (U : Band) => physical1576 d g q.p x.1 x.2 l U ∧
    Set.Icc ((D i).lo*κ) ((D i).hi*κ) ⊆ Set.Icc U.lo U.hi
  suffices goal : ∃ w : L → ℕ, o g i ≤ ∑ l, w l ∧ (∀ l, w l ≤ 1) ∧
      ∀ l, 0 < w l → ∃ U, Q l U by
    obtain ⟨w,lo,up,bds⟩ := goal
    obtain ⟨U,h₁,h₂,h₃⟩ := setCover1582 w r.tree r.sep r.all Q _ lo up bds
    refine ⟨w,U,h₁,h₂,?_⟩
    intro l hl
    obtain ⟨⟨p,s⟩,e⟩ := h₃ l hl
    exact ⟨p,s,e⟩
  unfold Q
  cases i with
  | inl z =>
    obtain ⟨k,hz,hk⟩ := inst
    obtain ⟨w,lo,up,m⟩ := active1580 d q.p g z.2 (hcur q.p rfl)
      (col1557 d p₀ t q x z.1) _ hx
    refine ⟨w,lo,up,?_⟩
    intro l hl
    obtain ⟨J,hJ,hlo,hhi⟩ := m l hl
    rw [hz] at hJ
    have hc' := primary1687Split d sys p₀ pr cap Z C shape current r t j ht hκ x k hk z.2 l g J hJ hlo hhi
    rw [← hz] at hc'
    exact hc'
  | inr z =>
    have he : extraAut1577 r.B z = g := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hi)).2
    obtain ⟨l,U,hm,hs⟩ := extra1687Split d sys p₀ pr cap Z C shape current r t j ht hκ hc x z inst
    rw [he] at hm
    refine ⟨fun i => if i = l then 1 else 0,?_,?_,?_⟩
    · change 1 ≤ ∑ i : L, if i = l then (1:ℕ) else 0
      simp
    · intro i
      change (if i = l then (1:ℕ) else 0) ≤ 1
      split <;> omega
    · intro y hy
      by_cases e : y = l
      · subst y
        exact ⟨U,hm,hs⟩
      · simp [e] at hy

end

section
open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
open Erdos366.Rho Erdos366.SplitDigits Erdos366.BatchGate Erdos366.Columns OAI.NumberTheory.Beal.Profile
open Global366.GainLink.Packet WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.QuotientTerm Erdos366.Paths

theorem liveAccount1691Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)
    (seq : splitSequence E pr p₀) (K : ℝ)
    (cur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) (J n₀ : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r₀ : Run1883 d sys p₀ pr cap Z₀ C shape current G),
    sharpRun1883 d sys p₀ pr cap Z₀ C shape current K r₀ →
    ∀ (t : List (Move1493Wide d G cap)), t.length < G → ∀ (j₀ : Fin (G^2)),
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r₀ t j₀
    let h := (G:ℝ)^(1/8:ℝ)
    ∀ (p : Fin (G^2) → Fin n₀ → ℕ), (∀ i, admissiblePrimes E G (p i)) →
    let Q := aux1680 p
    ∀ {v : FinPlace E}, v.resPrime.val = r₀.p →
    ∀ {κ : ℝ} (Z : ScaledModel v κ), 0 < κ → ∀ l : ℕ, l ≤ G^40 →
    ∀ {I : Type} [Fintype I] (ι : I → Alphabet d) (ρ : I ≃ Fin (Fintype.card I))
      (b : Fin (batch G)) (z : Fin q.p.A × I)
      {β : Type} {N r s : ℕ}
      (A : Gal(E/ℚ) → Finset β) (B : Gal(E/ℚ) → β → Band) (o : Gal(E/ℚ) → β → ℕ)
      (T : Gal(E/ℚ) → β → ℝ) (m : residueSlots1672 E Q → ℝ)
      (R : Read Z.series (fun _ => (restrictTo d q.p ι).env))
      {a u : ℝ}, 0 ≤ a → a ≤ u → u ≤ (G:ℝ)^250 →
    ∀
    (_hp : (prefixes (restrictTo d q.p ι) pr l).read Z ≤ R)
    (_hj : ∀ j : Fin q.p.A × I, (key1656 d p₀ t q j.1,ρ j.2) < (key1656 d p₀ t q z.1,ρ z.2) →
      Read.tap (up u) (fun _ => signal (restrictTo d q.p ι) j.1 b (ident1615 E I j.2)) ≤ R)
    (_h₀ : Read.tap (up a) (fun _ => signal (restrictTo d q.p ι) z.1 b (ident1615 E I z.2)) ≤ R)
    (_hj₁ : 1 ≤ J)
    (_hn : 1 ≤ N) (_hr : J+N-1 ≤ r) (_hs₁ : r < s)
    (_ho : ∀ g, ∀ i ∈ A g, o g i ∈ Set.Icc 1 J)
    (_ht : ∀ g, ∀ i ∈ A g, T g i ∈ Set.Icc a u)
    (_hm : ∀ x, m x ∈ Set.Icc a u)
    (_hy : ∀ x, Read.tap (up (m x)) (fun _ y =>
      residueMap x.2.val (signal (restrictTo d q.p ι) z.1 b (ident1615 E I z.2) y)) ≤ R)
    (_hb : ∀ g, ∃ b : Set ℝ, IsBand b ∧ SimpleBand (v.resPrime.val:ℝ) b ∧
      ∀ i ∈ A g, (B g i : Set ℝ) ⊆ b)
    (_he : ∀ g, ∀ i ∈ A g, (B g i).hi * T g i ≤ Erdos366.Rho.top v.resPrime N r s)
    (_hx : ∀ g, ∀ i ∈ A g,
      (arithmetic Z q.p.out (incl v) g 0 (o g i) r s ((B g i).up 0 (T g i))).read
        (fun _ y => modO (v.resPrime.val^r) (signal (restrictTo d q.p ι) z.1 b (ident1615 E I z.2) y)) ≤ R) 
    (saving : ℝ) (_credit :
      (u-a) * (fills1679 r₀.B (t.length+1) + ∑ k, owed1683 d p₀ t q z.1 k) + saving ≤
        (∑ g, area1668 (A g) (B g) (o g) (fun i => T g i - a) J) +
          ∑ x : residueSlots1672 E Q, (m x - a) * Real.log (Nat.card (rf186 x.2.val))),
    (R ⊔ Read.tap (up u) (fun _ => signal (restrictTo d q.p ι) z.1 b (ident1615 E I z.2))).cost - R.cost ≤
      Asymptotic.const Z.U (q.p.out.mass*((u-a) * ((asFactors1497Wide d p₀ pr t q).width l z.1 +
        (Module.finrank ℚ E:ℝ)*Real.log (factors (scaledMass d) (reserveDepth d p₀ G) (ι z.2)) +
        (Module.finrank ℚ E:ℝ)*(h+Real.log 2+7)) - saving)) := by
  filter_upwards [column1679Split d sys p₀ pr cap Z₀ C shape current seq K cur,
    room1684 d pr p₀ seq J, auxiliary1680 E pr n₀]
    with G value room aux r₀ sharp t len j₀ q h p pp Q v hv κ Z hκ l hl I inst ι ρ b z
      β N r s A B o T m R a u ha hau hu hp hj h₀ hj₁ hn hr hs ho ht hm hy hb he hx saving credit
  let W := baseWidth1514 d pr p₀ G
  let F := W + fills1679 r₀.B (t.length+1) / (Module.finrank ℚ E:ℝ)
  have hF : W ≤ F := le_add_of_nonneg_right
    (div_nonneg (nonneg1689 r₀.B _) (Nat.cast_nonneg _))
  have cancel : (Module.finrank ℚ E:ℝ) * (F - W) = fills1679 r₀.B (t.length+1) := by
    unfold F
    rw [add_sub_cancel_left,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Module.finrank_pos (R:=ℚ) (M:=E)).ne')]
  obtain ⟨_,eq,sp,lo,hi,_,unit⟩ := prime1585Split d sys p₀ pr cap Z₀ C shape current r₀
  rw [eq,← hv] at sp lo hi unit
  have plo : (G:ℝ)^6/2 ≤ Real.log v.resPrime.val := (half_le_self (by positivity)).trans lo
  obtain ⟨hQ,hpQ,hpos,logQ⟩ := aux p pp v.resPrime.val plo
  have ready (σ) := room t q v.resPrime.val plo hi l hl F hF ι z σ h _ (by unfold h; positivity) hpos logQ
  have grid := grid1585Split d sys p₀ pr cap Z₀ C shape current r₀ t j₀
  refine account1685 d p₀ t q F h ι ρ b z Z pr l A B o Q T m R grid ?_ ha hau hu
    (fun σ => (ready σ).1) (fun σ => (ready σ).2) hp hj h₀ sp hκ hj₁ hn hr hs (unit l)
    ho hQ (hpQ l) ht hm hy hb he hx saving ?_
  · intro σ x
    exact Finset.expect_le Finset.univ_nonempty fun y _ =>
      pow_le_pow_left₀ (norm_nonneg _) (value r₀ sharp t len j₀ b σ (x.1,ι x.2) y) 2
  · rw [cancel]
    exact credit

end

section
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
  (r : Run1883 d sys p₀ pr cap Z₀ C shape current G)
  (t : List (Move1493Wide d G cap)) (j : Fin (G^2))
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

variable {I : Type} [Fintype I] (ι : I → Alphabet d)

theorem supply1692Split (hg : 0 < G) (hd : 40*depth shape ≤ G) (hκ : 0 < κ) :
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r t j
    let b := liveCell1552Split d sys p₀ pr cap Z₀ C shape current r t j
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

section
open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
open Erdos366.Rho Erdos366.SplitDigits Erdos366.BatchGate Erdos366.Columns OAI.NumberTheory.Beal.Profile
open Global366.GainLink.Packet WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.QuotientTerm Erdos366.Paths

theorem savings1696Split (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)
    (seq : splitSequence E pr p₀) (K : ℝ)
    (cur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) (J n₀ : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r₀ : Run1883 d sys p₀ pr cap Z₀ C shape current G),
    sharpRun1883 d sys p₀ pr cap Z₀ C shape current K r₀ →
    ∀ (t : List (Move1493Wide d G cap)), t.length < G → ∀ (j₀ : Fin (G^2)),
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r₀ t j₀
    let h := (G:ℝ)^(1/8:ℝ)
    ∀ (p : Fin (G^2) → Fin n₀ → ℕ), (∀ i, admissiblePrimes E G (p i)) →
    let Q := aux1680 p
    ∀ {v : FinPlace E}, v.resPrime.val = r₀.p →
    ∀ {κ : ℝ} (Z : ScaledModel v κ), 0 < κ → ∀ l : ℕ, l ≤ G^40 →
    ∀ {I : Type} [Fintype I] (ι : I → Alphabet d) (ρ : I ≃ Fin (Fintype.card I))
      (b : Fin (batch G)) (z : Fin q.p.A × I)
      {A B : Type} [Fintype B] {N r s : ℕ}
      (F : Gal(E/ℚ) → Finset A) (D : A → Band) (o : Gal(E/ℚ) → A → ℕ) (W : B → Band)
      (f : Gal(E/ℚ) → B → Fin J → ℝ) (m : residueSlots1672 E Q → ℝ)
      (R : Read Z.series (fun _ => (restrictTo d q.p ι).env)) {a β : ℝ},
    0 ≤ a → 0 ≤ β → a+β ≤ (G:ℝ)^250 →
    let U := restrictTo d q.p ι
    let X := signal U z.1 b (ident1615 E I z.2)
    (prefixes U pr l).read Z ≤ R →
    (∀ j : Fin q.p.A × I, (key1656 d p₀ t q j.1,ρ j.2) < (key1656 d p₀ t q z.1,ρ z.2) →
      Read.tap (up (a+β)) (fun _ => signal U j.1 b (ident1615 E I j.2)) ≤ R) →
    Read.tap (up a) (fun _ => X) ≤ R →
    1 ≤ J → 1 ≤ N → J+N-1 ≤ r → r < s →
    (∀ g, ∀ i ∈ F g, o g i ∈ Set.Icc 1 J) →
    (∀ g c i, f g c i ∈ Set.Icc 0 β) → (∀ x, m x ∈ Set.Icc 0 β) →
    (∀ x, Read.tap (up (a+m x)) (fun _ y => residueMap x.2.val (X y)) ≤ R) →
    (∀ i j, i ≠ j → Disjoint ((Sum.elim D W i : Band) : Set ℝ) ((Sum.elim D W j : Band) : Set ℝ)) →
    (∃ Y : Set ℝ, IsBand Y ∧ SimpleBand (v.resPrime.val:ℝ) Y ∧
      ∀ i, ((Sum.elim D W i : Band) : Set ℝ) ⊆ Y) →
    (∑ g, ∑ i ∈ F g, (o g i:ℝ) * (D i).len) =
      fills1679 r₀.B (t.length+1) + ∑ k, owed1683 d p₀ t q z.1 k →
    (∀ g, ∀ i ∈ F g, (D i).hi * (a+β) ≤ Erdos366.Rho.top v.resPrime N r s ∧
      jet1559 U Z g (o g i) r s (D i) (a+β) X ≤ R) →
    (∀ c, (W c).hi * (a+β) ≤ Erdos366.Rho.top v.resPrime N r s) →
    (∀ g c (i : Fin J), jet1559 U Z g (i.val+1) r s (W c) (a+f g c i) X ≤ R) →
    (R ⊔ Read.tap (up (a+β)) (fun _ => X)).cost - R.cost ≤
      Asymptotic.const Z.U (q.p.out.mass*(β * ((asFactors1497Wide d p₀ pr t q).width l z.1 +
        (Module.finrank ℚ E:ℝ)*Real.log (factors (scaledMass d) (reserveDepth d p₀ G) (ι z.2)) +
        (Module.finrank ℚ E:ℝ)*(h+Real.log 2+7)) -
        ((∑ g, ∑ c, ∑ i, (W c).len * f g c i) +
          ∑ x : residueSlots1672 E Q, m x * Real.log (Nat.card (rf186 x.2.val))))) := by
  filter_upwards [liveAccount1691Split d sys p₀ pr cap Z₀ C shape current seq K cur J n₀]
    with G account r₀ sharp t len j₀ q h p pp Q v hv κ Z hκ l hl I inst ι ρ b z A B inst' N r s F D o W
      f m R a β ha hβ hu U X hp hj h₀ hj₁ hn hr hs ho ht hm hy sep simple bill old top fresh
  let S := (∑ g, ∑ c, ∑ i, (W c).len * f g c i) +
    ∑ x : residueSlots1672 E Q, m x * Real.log (Nat.card (rf186 x.2.val))
  have sub (x : ℝ) (hx : x ∈ Set.Icc 0 β) : a+x ∈ Set.Icc a (a+β) :=
    ⟨le_add_of_nonneg_right hx.1,add_le_add le_rfl hx.2⟩
  have hsub := (show a+β-a = β by ring)
  have useIt := account r₀ sharp t len j₀ p pp hv Z hκ l hl ι ρ b z (N:=N) (r:=r) (s:=s)
    (slots1695 (C:=B) F J) (fun _ => band1695 D W J) (orders1695 (C:=B) o J) (heights1695 (A:=A) J f a β)
    (fun x => a+m x) R ha (le_add_of_nonneg_right hβ) hu hp hj h₀ hj₁ hn hr hs
  suffices bound : (R ⊔ Read.tap (up (a+β)) (fun _ => X)).cost - R.cost ≤
      Asymptotic.const Z.U (q.p.out.mass*((a+β-a) * ((asFactors1497Wide d p₀ pr t q).width l z.1 +
        (Module.finrank ℚ E:ℝ)*Real.log (factors (scaledMass d) (reserveDepth d p₀ G) (ι z.2)) +
        (Module.finrank ℚ E:ℝ)*(h+Real.log 2+7)) - S)) by
    rw [hsub] at bound
    exact bound
  refine useIt ?_ ?_ (fun x => sub _ (hm x)) hy ?_ ?_ ?_ S ?_
  · rintro g (i|⟨c,i⟩) hi
    · exact ho g i (Finset.inl_mem_disjSum.mp hi)
    · exact ⟨Nat.succ_pos _,i.isLt⟩
  · rintro g (i|⟨c,i⟩) hi
    · exact ⟨le_add_of_nonneg_right hβ,le_rfl⟩
    · exact sub _ (ht g c i)
  · obtain ⟨Y,hY,hS,hU⟩ := simple
    intro g
    refine ⟨Y,hY,hS,?_⟩
    rintro (i|⟨c,j⟩) _
    · exact hU (.inl i)
    · exact hU (.inr c)
  · rintro g (i|⟨c,i⟩) hi
    · exact (old g i (Finset.inl_mem_disjSum.mp hi)).1
    · exact (mul_le_mul_of_nonneg_left (sub _ (ht g c i)).2
        ((W c).pos.trans (W c).lt).le).trans (top c)
  · rintro g (i|⟨c,i⟩) hi
    · exact (old g i (Finset.inl_mem_disjSum.mp hi)).2
    · exact fresh g c i
  · exact debit1695 F D o W J f a β m (fun x => Real.log (Nat.card (rf186 x.2.val)))
      _ hβ (fun g c i => (ht g c i).1) (fun g i hi => (ho g i hi).2) sep bill

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder Finset
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2800000
set_option maxRecDepth 21000
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z₀ C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
variable {κ : ℝ}

theorem pastCover1697Split (ht : t.length < G) (hκ : 0 < κ) (hc : 1 ≤ C)
    (hcur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r t j
    let m : Fin G := ⟨t.length,ht⟩
    let M := fun i : used1689 G t.length => pastRows1682 d t i.val
    let J := filled1689 r.B (t.length+1)
    let τ := fun i : J => extraAut1577 r.B i.val
    let D := older1694 d r.B r.t (picks1509Wide d t j) m hc r.caps hκ
    ∀ α : Fin q.p.A,
    let y := fun i : used1689 G t.length => key1656 d p₀ t q α i.val
    let o := height1569 (H:=J) d M y
    ∀ (g : Gal(E/ℚ)) i, i ∈ tests1569 d M y τ g →
    ∀ x : Fin q.p.A × Alphabet d,
      (match i with
      | .inl z => active185 d g (middle1567 d z.2) (o g i) (q.word x.1 z.1.val)
      | .inr _ => True) →
      ∃ (w : L → ℕ) (U : L → Band),
        o g i ≤ Erdos366.CoordinateGate.total w r.tree ∧ Erdos366.CoordinateGate.total w r.tree ≤ max 1 (Fintype.card L) ∧
        ∀ l, 0 < w l → physical1576 d g q.p x.1 x.2 l (U l) ∧
          Set.Icc ((D i).lo*κ) ((D i).hi*κ) ⊆ Set.Icc (U l).lo (U l).hi ∧ w l = 1 := by
  intro q m M J τ D α y o g i hi x hx
  let M' : slots1557 G → Rows d := Sum.elim (pastRows1682 d t) (fun _ => reserveRows187 d)
  let y' : slots1557 G → Fin (Count d) := Sum.elim (key1656 d p₀ t q α) (fun _ => firstIdx187 d)
  have cov := covers1687Split d sys p₀ pr cap Z₀ C shape current r t j ht hκ hc hcur M' y'
  rcases i with ⟨k,b⟩|a
  · have hi' := Finset.inl_mem_disjSum.mp hi
    have h' : (Sum.inl k.val,b) ∈ cells1568 d M' y' g :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi').2⟩
    exact cov g (.inl (.inl k.val,b)) (Finset.inl_mem_disjSum.mpr h') ⟨k.val,rfl,k.property⟩ x hx
  · have hi' := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hi)).2
    exact cov g (.inr a.val) (Finset.inr_mem_disjSum.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩)) a.property x trivial

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder Finset
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2800000
set_option maxRecDepth 21000
open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile Erdos366.RawPacket
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

theorem issued1698Split (hc : 1 ≤ C)
    (cur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z₀ C shape current G)
      (t : List (Move1493Wide d G cap)) (j : Fin (G^2)) (ht : t.length < G)
      {v : FinPlace E}, v.resPrime.val = r.p → ∀ {κ : ℝ} (Z : ScaledModel v κ) (hκ : 0 < κ),
    ∀ {I : Type} [Fintype I] (ι : I → Alphabet d),
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r t j
    let m : Fin G := ⟨t.length,ht⟩
    let M := fun i : used1689 G t.length => pastRows1682 d t i.val
    let J := filled1689 r.B (t.length+1)
    let τ := fun i : J => extraAut1577 r.B i.val
    let D := older1694 d r.B r.t (picks1509Wide d t j) m hc r.caps hκ
    let V := restrictTo d q.p ι
    let body := liveCell1552Split d sys p₀ pr cap Z₀ C shape current r t j
    ∃ P : (Fin q.p.A × I) → Read Z.series (fun _ => V.env),
    (∀ x, (P x).Realizes (fun k =>
      ((body x.1 (ι x.2)).body (Z.series.lab k)).comap (fun y => y x))) ∧
    ∀ heights : Fin q.p.A × I → ℝ, (∀ z, 0 ≤ heights z ∧ heights z ≤ (G:ℝ)^250) →
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ ∀ r' s : ℕ,
    max 1 (Fintype.card L)+N-1 ≤ r' → r' < s → N ≤ v.resPrime.val^(s-r') →
    ∀ (z : Fin q.p.A × I) (b : Fin (batch G)),
    let H := heights z
    let X := fun α => signal V α b (ident1615 E I z.2)
    ∀ R : Read Z.series (fun _ => V.env), (∀ x, P x ≤ R) → V.markers.read Z ≤ R →
    (∀ α, key1656 d p₀ t q α < key1656 d p₀ t q z.1 → Read.tap (up H) (fun _ => X α) ≤ R) →
    let y := fun i : used1689 G t.length => key1656 d p₀ t q z.1 i.val
    let o := height1569 (H:=J) d M y
    ∀ (g : Gal(E/ℚ)) i, i ∈ tests1569 d M y τ g →
    (D i).hi * H ≤ Erdos366.Rho.top v.resPrime N r' s ∧
      jet1559 V Z g (o g i) r' s (D i) H (X z.1) ≤ R := by
  filter_upwards [height1588 (depth shape), supplied1690 d p₀] with G size step r t j ht v hv κ Z hκ I fi ι
  intro q m M J τ D V body
  obtain ⟨hg,hd,hD⟩ := size
  obtain ⟨P,hP,marks⟩ := supply1692Split d sys p₀ pr cap Z₀ C shape current r t j Z ι hg hd hκ
  refine ⟨P,hP,?_⟩
  intro heights hheight
  let y := fun α (i : used1689 G t.length) => key1656 d p₀ t q α i.val
  let o := fun α => height1569 (H:=J) d M (y α)
  let inds := fun α => Σ g : Gal(E/ℚ), ↥(tests1569 d M (y α) τ g)
  let active := fun α (i : inds α) (x : Fin q.p.A × I) => match i.2.val with
    | .inl c => active185 d i.1 (middle1567 d c.2) (o α i.1 i.2.val) (q.word x.1 c.1.val)
    | .inr _ => True
  have cov := pastCover1697Split d sys p₀ pr cap Z₀ C shape current r t j ht hκ hc cur
  have point := fun z : Fin q.p.A × I =>
    marks (fun i : inds z.1 => i.1) (fun i => D i.2.val)
      (fun i => o z.1 i.1 i.2.val) (active z.1) (heights z) (hheight z).1
      (by rw [r.dep]; exact (hheight z).2.trans hD)
      (fun i x hx => cov z.1 i.1 i.2.val i.2.property (x.1,ι x.2) (by
        rcases i with ⟨g,⟨c,hc'⟩⟩
        cases c <;> exact hx))
  have grid := grid1585Split d sys p₀ pr cap Z₀ C shape current r t j
  obtain ⟨_,eq,_,lo,_⟩ := prime1585Split d sys p₀ pr cap Z₀ C shape current r
  rw [eq,← hv] at lo
  filter_upwards [Filter.eventually_all.mpr point,eventually_ge_atTop 1]
    with N ready hn
  refine ⟨hn,?_⟩
  intro r' s hr hs hpow z b H X R hR hm earlier y' o' g i hi
  obtain ⟨top,raw⟩ := (ready z).2 r' s hr hs hpow
  have energy := top ⟨g,i,hi⟩
  have ok := sizes1569 d M y' τ g i hi
  refine ⟨energy,?_⟩
  have fromRaw := raw R hR hm ⟨g,i,hi⟩
  rcases i with ⟨k,l⟩ | u
  · have hk : k.val.val < t.reverse.length := by rw [List.length_reverse]; exact k.property
    let x := t.reverse[k.val.val]
    have hx : t.reverse[k.val.val]? = some x := List.getElem?_eq_getElem hk
    have hp := (tall1568 d M y' g (Finset.inl_mem_disjSum.mp hi)).2
    have heq : M k = x.M := by simp [M,pastRows1682,past1497,hx]
    rw [heq] at hp
    refine step Z lo t q ι z b grid g (D (.inl (k,l))).lo (D (.inl (k,l))).hi H (middle1567 d l)
      (o' g (.inl (k,l))) N r' s hκ ok.1 hn
      ((Nat.sub_le_sub_right (Nat.add_le_add_right ok.2 N) 1).trans hr) hs
      (D (.inl (k,l))).pos (hheight z).1 energy R earlier (.inr ⟨k.val,x,hx,hp,?_⟩)
    intro α ha
    exact fromRaw (α,z.2) ha b
  · exact step Z lo t q ι z b grid g (D (.inr u)).lo (D (.inr u)).hi H 0
      (o' g (.inr u)) N r' s hκ ok.1 hn
      ((Nat.sub_le_sub_right (Nat.add_le_add_right ok.2 N) 1).trans hr) hs
      (D (.inr u)).pos (hheight z).1 energy R earlier (.inl (fun α => fromRaw (α,z.2) trivial b))

end

section
open Erdos366.QuotientTerm Erdos366.Columns Erdos366.BatchGate WindowPrice
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder Finset
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 5500000
set_option maxRecDepth 26000
open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile Erdos366.RawPacket
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

theorem framePrice1700Split (seq : splitSequence E pr p₀) (K : ℝ) (hc : 1 ≤ C)
    (cur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) (n₀ : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1883 d sys p₀ pr cap Z₀ C shape current G),
    sharpRun1883 d sys p₀ pr cap Z₀ C shape current K r →
    ∀ (t : List (Move1493Wide d G cap)) (j : Fin (G^2)) (ht : t.length < G)
      {v : FinPlace E}, v.resPrime.val = r.p → ∀ {κ : ℝ} (Z : ScaledModel v κ) (hκ : 0 < κ),
    ∀ {I : Type} [Fintype I] (ι : I → Alphabet d),
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r t j
    let V := restrictTo d q.p ι
    let W := newer1694 d r.B r.t ⟨t.length,ht⟩ κ hκ
    let J := max 1 (Fintype.card L)
    let body := liveCell1552Split d sys p₀ pr cap Z₀ C shape current r t j
    ∃ P : (Fin q.p.A × I) → Read Z.series (fun _ => V.env),
    (∀ x, (P x).Realizes (fun k =>
      ((body x.1 (ι x.2)).body (Z.series.lab k)).comap (fun y => y x))) ∧
    ∀ (a : Fin q.p.A → ℝ) (β : ℝ), 0 ≤ β → (∀ α, 0 ≤ a α ∧ a α+β ≤ (G:ℝ)^250) →
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ ∀ r' s : ℕ, J+N-1 ≤ r' → r' < s → N ≤ v.resPrime.val^(s-r') →
    (∀ c, (W c).hi * (G:ℝ)^250 ≤ Erdos366.Rho.top v.resPrime N r' s) ∧
    ∀ (p : Fin (G^2) → Fin n₀ → ℕ), (∀ i, admissiblePrimes E G (p i)) →
    let Q := aux1680 p
    ∀ (l : ℕ), l ≤ G^40 → ∀ (ρ : I ≃ Fin (Fintype.card I)) (z : Fin q.p.A × I) (b : Fin (batch G)),
    let X := signal V z.1 b (ident1615 E I z.2)
    ∀ (R : Read Z.series (fun _ => V.env)) (f : Gal(E/ℚ) → now1694 d G → Fin J → ℝ)
      (m : residueSlots1672 E Q → ℝ),
    (∀ x, P x ≤ R) → V.markers.read Z ≤ R → (prefixes V pr l).read Z ≤ R →
    (∀ y : Fin q.p.A × I, (key1656 d p₀ t q y.1,ρ y.2) < (key1656 d p₀ t q z.1,ρ z.2) →
      Read.tap (up (a z.1+β)) (fun _ => signal V y.1 b (ident1615 E I y.2)) ≤ R) →
    Read.tap (up (a z.1)) (fun _ => X) ≤ R →
    (∀ g c i, f g c i ∈ Set.Icc 0 β) → (∀ x, m x ∈ Set.Icc 0 β) →
    (∀ x, Read.tap (up (a z.1+m x)) (fun _ y => residueMap x.2.val (X y)) ≤ R) →
    (∀ g c (i : Fin J), jet1559 V Z g (i.val+1) r' s (W c) (a z.1+f g c i) X ≤ R) →
    (R ⊔ Read.tap (up (a z.1+β)) (fun _ => X)).cost - R.cost ≤
      Asymptotic.const Z.U (q.p.out.mass*(β * ((asFactors1497Wide d p₀ pr t q).width l z.1 +
        (Module.finrank ℚ E:ℝ)*Real.log (factors (scaledMass d) (reserveDepth d p₀ G) (ι z.2)) +
        (Module.finrank ℚ E:ℝ)*((G:ℝ)^(1/8:ℝ)+Real.log 2+7)) -
        ((∑ g, ∑ c, ∑ i, (W c).len * f g c i) +
          ∑ x : residueSlots1672 E Q, m x * Real.log (Nat.card (rf186 x.2.val))))) := by
  filter_upwards [savings1696Split d sys p₀ pr cap Z₀ C shape current seq K cur (max 1 (Fintype.card L)) n₀,
    issued1698Split d sys p₀ pr cap Z₀ C shape current hc cur,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*span1518 d))]
    with G price issue hw r sharp t j ht v hv κ Z hκ I inst ι q V W J body
  let pos : Fin G := ⟨t.length,ht⟩
  let pick := picks1509Wide d t j
  let D := older1694 d r.B r.t pick pos hc r.caps hκ
  let M := fun i : used1689 G t.length => pastRows1682 d t i.val
  let A := filled1689 r.B (t.length+1)
  let τ := fun i : A => extraAut1577 r.B i.val
  obtain ⟨_,eq,_,_,_,hinj,_⟩ := prime1585Split d sys p₀ pr cap Z₀ C shape current r
  rw [eq,← hv] at hinj
  have hp : 0 < (v.resPrime.val:ℝ) := Nat.cast_pos.mpr v.resPrime.property.pos
  obtain ⟨sep,Y⟩ := separated1694 d r.B r.t pick pos hc r.caps hκ hw hp hinj
  obtain ⟨P,realize,pass⟩ := issue r t j ht hv Z hκ ι
  refine ⟨P,realize,?_⟩
  intro a β hβ ha
  have avail := pass (fun z => a z.1 + β)
    (fun z => ⟨add_nonneg (ha z.1).1 hβ,(ha z.1).2⟩)
  filter_upwards [avail,finiteCap1700 v.resPrime W ((G:ℝ)^250)] with N ready top
  refine ⟨ready.1,?_⟩
  intro r' s hr hs hn
  refine ⟨top _ _ hn,?_⟩
  intro p pp Q l hl ρ z b X R f m hR markers prefix' earlier mid hf hm res jets
  let y := fun i : used1689 G t.length => key1656 d p₀ t q z.1 i.val
  have hb := oldBill1689 d r.B r.t hc r.caps hκ p₀ t q z.1 _
    (pos1579 d r.B r.t (left1694 pos) (pick ∘ left1694 pos) hκ)
  refine price r sharp t ht j p pp hv Z hκ l hl ι ρ b z (N:=N) (r:=r') (s:=s)
    (tests1569 d M y τ) D (height1569 (H:=A) d M y) W f m R (ha z.1).1 hβ (ha z.1).2
    prefix' earlier mid (le_max_left _ _) ready.1 hr hs (sizes1569 d M y τ) hf hm res sep Y hb ?_ ?_ jets
  · refine ready.2 r' s hr hs hn z b R hR markers ?_
    intro α hα
    exact earlier (α,z.2) ⟨⟨hα.le,le_rfl⟩,fun h => hα.not_ge h.1⟩
  · intro c
    exact (mul_le_mul_of_nonneg_left (ha z.1).2
      ((W c).pos.trans (W c).lt).le).trans (top _ _ hn c)

end

section
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1883 d sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
variable {κ : ℝ}

theorem primary1706Split (ht : t.length < G) (hκ : 0 < κ) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    let W := newer1694 d r.B r.t ⟨t.length,ht⟩ κ hκ
    ∀ (x : Fin q.p.A × Alphabet d) (m : Fin d.mesh.N)
      (l : L) (g : Gal(E/ℚ)) (J : Band),
      (l,g,J) ∈ now d q.p x.2 →
      J.lo ≤ (piece1567 d m).lo → (piece1567 d m).hi ≤ J.hi →
      ∃ U : Band, physical1576 d g q.p x.1 x.2 l U ∧
        Set.Icc ((W (j,m)).lo*κ) ((W (j,m)).hi*κ) ⊆ Set.Icc U.lo U.hi := by
  intro q W x m l g J mem lo hi
  let a := (⟨t.length,ht⟩ : Fin G)
  let s := letter1518 d ∘ word1509Wide d p₀ t q x
  let u := picks1509Wide d t j
  let c := Real.exp (r.t (site1512 r.B j a) + offset1518 d)
  have cp : 0 < c := Real.exp_pos _
  have slot : word1509Wide d p₀ t q x a = x.2 :=
    putHere1509 a (q.word x.1) x.2
  have pick : u a = j := by simp [u,a,picks1509Wide]
  have m0 : (l,g,J) ∈ now1512 d current (word1509Wide d p₀ t q x a) := by
    rw [slot]
    exact mem
  let R := entry1502 G c cp (l,g,J)
  have m1 : R ∈ (requested1510 r.B (s a) a (u a)).map (Erdos366.Phases.shift r.t) := by
    rw [pick]
    have perm := presentAt1512 d r.B (letter1518 d) r.t j current (offset1518 d)
      r.translated a (word1509Wide d p₀ t q x a)
    exact perm.mem_iff.mpr (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr m0,rfl⟩)
  have ins := installed1687Split r.B s u a (.inl rfl) (t.length+1) (Nat.lt_succ_self _) ht
  have hr := List.map_subset (Erdos366.Phases.shift r.t) ins m1
  obtain ⟨U,hu,h₁,h₂⟩ := raw1687Split d sys p₀ pr cap Z C shape current r t j ht x R hr
  refine ⟨U,hu,Set.Icc_subset_Icc ?_ ?_⟩
  · rw [←h₁]
    change c * J.lo ≤ c / κ * (piece1567 d m).lo * κ
    rw [mul_right_comm,div_mul_cancel₀ _ hκ.ne']
    exact mul_le_mul_of_nonneg_left lo cp.le
  · rw [←h₂]
    change c / κ * (piece1567 d m).hi * κ ≤ c * J.hi
    rw [mul_right_comm,div_mul_cancel₀ _ hκ.ne']
    exact mul_le_mul_of_nonneg_left hi cp.le

theorem covers1706Split (ht : t.length < G) (hκ : 0 < κ)
    (hcur : ∀ {n₀ : ℕ} (p : Plan d n₀), p.current = current → currentBands d p) :
    let q := schedule1883 d sys p₀ pr cap Z C shape current r t j
    let W := newer1694 d r.B r.t ⟨t.length,ht⟩ κ hκ
    ∀ (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (a : ℕ) (x : Fin q.p.A × Alphabet d),
      active185 d g (middle1567 d m) a x.2 →
      ∃ (w : L → ℕ) (U : L → Band),
        a ≤ Erdos366.CoordinateGate.total w r.tree ∧
        Erdos366.CoordinateGate.total w r.tree ≤ max 1 (Fintype.card L) ∧
        ∀ l, 0 < w l → physical1576 d g q.p x.1 x.2 l (U l) ∧
          Set.Icc ((W (j,m)).lo*κ) ((W (j,m)).hi*κ) ⊆ Set.Icc (U l).lo (U l).hi ∧ w l = 1 := by
  intro q W g m a x h
  let D := W (j,m)
  let Q := fun l (U : Band) => physical1576 d g q.p x.1 x.2 l U ∧
    Set.Icc (D.lo*κ) (D.hi*κ) ⊆ Set.Icc U.lo U.hi
  obtain ⟨w,lo,hi,hj⟩ := active1580 d q.p g m (hcur q.p rfl) x.2 a h
  have each (l : L) (hl : 0 < w l) : ∃ U, Q l U := by
    obtain ⟨J,hJ,hlo,hhi⟩ := hj l hl
    exact primary1706Split d sys p₀ pr cap Z C shape current r t j ht hκ x m l g J hJ hlo hhi
  obtain ⟨U,h₁,h₂,h₃⟩ := setCover1582 w r.tree r.sep r.all Q a lo hi each
  refine ⟨w,U,h₁,h₂,?_⟩
  intro l hl
  obtain ⟨⟨p,s⟩,e⟩ := h₃ l hl
  exact ⟨p,s,e⟩

end

section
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
  (r : Run1883 d sys p₀ pr cap Z₀ C shape current G)
  (t : List (Move1493Wide d G cap)) (j : Fin (G^2))
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

variable {I : Type} [Fintype I] (ι : I → Alphabet d)

theorem supplied1706Split (ht : t.length < G) (hd : 40*depth shape ≤ G) (hκ : 0 < κ)
    (hcur : ∀ {n₀ : ℕ} (p : Plan d n₀), p.current = current → currentBands d p)
    (H : ℝ) (hH : 0 ≤ H) (hU : H ≤ (G:ℝ)^300 / 3^depth r.tree) :
    let q := schedule1883 d sys p₀ pr cap Z₀ C shape current r t j
    let V := restrictTo d q.p ι
    let W := newer1694 d r.B r.t ⟨t.length,ht⟩ κ hκ
    let J := max 1 (Fintype.card L)
    let body := liveCell1552Split d sys p₀ pr cap Z₀ C shape current r t j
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
  have cover := covers1706Split d sys p₀ pr cap Z₀ C shape current r t j ht hκ hcur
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

section
open Global366.GainLink.Packet
open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 720000
set_option maxRecDepth 15500

local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

open Erdos366.QuotientTerm Erdos366.SingleRuns Erdos366.Paths
open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.MixedGate Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
set_option maxHeartbeats 2250000
set_option maxRecDepth 23000
local notation "F₀" => Alphabet d ⊕ Y₀

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥(blank1593 d (Extra (Padded d))).positiveMass → Labels E L)
  (r : Run1883 (blank1593 d (Extra (Padded d))) sys p₀ pr cap Z₀ C shape current G)
  (t : List (Move1493Wide (blank1593 d (Extra (Padded d))) G cap))
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

theorem current1719Split (ht : t.length < G) (hd : 40*depth shape ≤ G) (hκ : 0 < κ)
    (hcur : ∀ {n₀ : ℕ} (p : Plan D₀ n₀), p.current = current → currentBands D₀ p)
    (hU : (G:ℝ)^250 ≤ (G:ℝ)^300 / 3^depth shape) :
    let W := newer1694 D₀ r.B r.t ⟨t.length,ht⟩ κ hκ
    let J := max 1 (Fintype.card L)
    ∀ᶠ N : ℕ in atTop, ∀ j : Fin (G^2), 1 ≤ N ∧ ∀ r' s : ℕ, J+N-1 ≤ r' → r' < s →
    N ≤ v.resPrime.val^(s-r') →
    let q := schedule1883 D₀ sys p₀ pr cap Z₀ C shape current r t j
    let V := restrictTo D₀ q.p (spare1595 d Y₀)
    let e := ∑ _ : Fin q.p.A × F₀, phase1503 E r.tree G
    (∀ m, (W (j,m)).hi*(G:ℝ)^250 ≤ Erdos366.Rho.top v.resPrime N r' s) ∧
    ∃ (B : Read Z.series (fun _ => V.env)) (c a : Family V.Ω),
      B.Realizes (fun k => a (Z.series.lab k)) ∧
      (V.background.read Z).Realizes (fun k => c (Z.series.lab k)) ∧
      Covers Z V.env c a e ∧
      ∀ (R : Read Z.series (fun _ => V.env)), B ≤ R → V.markers.read Z ≤ R →
      ∀ (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (i : Fin (Fintype.card L))
        (x : Alphabet d), active185 d g (middle1567 d m) (i.val+1) x →
      ∀ (α : Fin q.p.A) (b : Fin (batch G)) (H : ℝ), 0 ≤ H → H ≤ (G:ℝ)^250 →
        jet1559 V Z g (i.val+1) r' s (W (j,m)) H
          (signal V α b (ident1615 E F₀ (Sum.inl x))) ≤ R := by
  intro W J
  refine eventually_all.mpr fun j => ?_
  let u := spare1595 d Y₀
  have hg : 0 < G := (Nat.zero_le _).trans_lt ht
  obtain ⟨P,realP,_⟩ := supply1692Split D₀ sys p₀ pr cap Z₀ C shape current r t j Z u hg hd hκ
  obtain ⟨c,a,hB,hR,hc⟩ := coverCost1655Split D₀ sys p₀ pr cap Z₀ C shape current r t j u Z P realP
  have pass := supplied1706Split D₀ sys p₀ pr cap Z₀ C shape current r t j Z u ht hd hκ
    hcur ((G:ℝ)^250) (by positivity) (by rw [r.dep]; exact hU)
  filter_upwards [pass] with N ready
  refine ⟨ready.1,?_⟩
  intro r' s hr hs hn q V e
  obtain ⟨top,active⟩ := ready.2 r' s hr hs hn
  refine ⟨top,_,c,a,hB,hR,hc,?_⟩
  intro R hb hm g m i x₀ hx α b H hh hlim
  have mark : active185 D₀ g (middle1567 D₀ m) (i.val+1) (u (Sum.inl x₀)) := by
    obtain ⟨z,rfl,hw⟩ := hx
    exact ⟨z,rfl,hw⟩
  have full := (active P R realP (fun x => (Finset.le_sup (f:=P) (Finset.mem_univ x)).trans hb)
    hm g m (i.val+1) (Nat.succ_pos _) (Sum.inl x₀) mark α b).2
  have order : i.val+1 ≤ J := i.isLt.trans_le (le_max_right _ _)
  have less := lower1678 (Z:=Z) (I:=V.out) (g:=g) (D:=W (j,m)) hκ (Nat.succ_pos i.val)
    ready.1 ((Nat.sub_le_sub_right (Nat.add_le_add_right order N) 1).trans hr) hs
    (le_refl (0:ℝ)) hh hlim (by rw [zero_add]; exact top m)
  rw [zero_add] at less
  have typed : V.env.Typed V.out (fun y => modO (v.resPrime.val^r')
      (signal V α b (ident1615 E F₀ (Sum.inl x₀)) y)) :=
    fun _ _ h => congrArg _ ((literal V α b (ident1615 E F₀ (Sum.inl x₀))).typed h)
  exact le_trans (Probe.read_mono (.of_forall fun _ => typed) less) full

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exposure1679Split
#print axioms Erdos366.Skeleton.Neutral.terminal1679Split
#print axioms Erdos366.Skeleton.Neutral.column1679Split
#print axioms Erdos366.Skeleton.Neutral.installed1687Split
#print axioms Erdos366.Skeleton.Neutral.raw1687Split
#print axioms Erdos366.Skeleton.Neutral.primary1687Split
#print axioms Erdos366.Skeleton.Neutral.extra1687Split
#print axioms Erdos366.Skeleton.Neutral.covers1687Split
#print axioms Erdos366.Skeleton.Neutral.liveAccount1691Split
#print axioms Erdos366.Skeleton.Neutral.supply1692Split
#print axioms Erdos366.Skeleton.Neutral.savings1696Split
#print axioms Erdos366.Skeleton.Neutral.pastCover1697Split
#print axioms Erdos366.Skeleton.Neutral.issued1698Split
#print axioms Erdos366.Skeleton.Neutral.framePrice1700Split
#print axioms Erdos366.Skeleton.Neutral.primary1706Split
#print axioms Erdos366.Skeleton.Neutral.covers1706Split
#print axioms Erdos366.Skeleton.Neutral.supplied1706Split
#print axioms Erdos366.Skeleton.Neutral.current1719Split
