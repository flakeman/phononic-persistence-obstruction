structure PhononicFiltration where
  coupled : Nat → Nat → Nat → Prop
  nested : ∀ {a b u v : Nat}, a ≤ b → coupled a u v → coupled b u v

inductive BandConnected (P : PhononicFiltration) (cut : Nat) : Nat → Nat → Prop where
  | refl (u : Nat) : BandConnected P cut u u
  | bond {u v : Nat} (h : P.coupled cut u v) : BandConnected P cut u v
  | flip {u v : Nat} (h : BandConnected P cut u v) : BandConnected P cut v u
  | trans {u v w : Nat} (h₁ : BandConnected P cut u v)
      (h₂ : BandConnected P cut v w) : BandConnected P cut u w

structure PhononicMode (P : PhononicFiltration) (cut : Nat) where
  displacement : Nat → Int
  locked : ∀ {u v : Nat}, P.coupled cut u v → displacement u = displacement v

private theorem connected_persists (P : PhononicFiltration)
    {low high u v : Nat} (hcut : low ≤ high)
    (h : BandConnected P low u v) : BandConnected P high u v := by
  induction h with
  | refl x => exact BandConnected.refl x
  | bond hb => exact BandConnected.bond (P.nested hcut hb)
  | flip hab ih => exact BandConnected.flip ih
  | trans hab hbc ih₁ ih₂ => exact BandConnected.trans ih₁ ih₂

private theorem mode_constant (P : PhononicFiltration) (cut : Nat)
    (m : PhononicMode P cut) {u v : Nat}
    (h : BandConnected P cut u v) :
    m.displacement u = m.displacement v := by
  induction h with
  | refl x => rfl
  | bond hb => exact m.locked hb
  | flip hab ih => exact ih.symm
  | trans hab hbc ih₁ ih₂ => exact ih₁.trans ih₂

def phononicPersistenceObstructionChallenge : Prop :=
  ∀ (P : PhononicFiltration) (low high u v : Nat)
    (m : PhononicMode P high),
    low ≤ high →
    m.displacement u ≠ m.displacement v →
    ¬ BandConnected P low u v

theorem phononic_persistence_obstruction :
    phononicPersistenceObstructionChallenge := by
  intro P low high u v m hcut hneq hpath
  apply hneq
  exact mode_constant P high m (connected_persists P hcut hpath)