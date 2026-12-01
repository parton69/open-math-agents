import OddCofactor15.Certificate024
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk200 : Certificate := (E (J 7 (P (P (S (State.search 5 6 13 5) chunk199) (E (J 53 (P (P (P (P (P (P (P (P (P (P D (E (J 209 D) D)) (E (J 227 D) D)) D) (E (J 281 D) D)) D) D) (E (J 477 D) D)) (E (J 647 D) D)) D) D)) (E (J 91 D) (E (J 97 D) (E (J 97 D) D))))) D)) (E (J 13 (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 45 D) D)) D) D)) D) D) (E (P (P (P (P (P D (E (J 59 D) D)) D) (E (J 69 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 67 D) D)) D) (E (J 81 D) D)) D) D) (E (J 143 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P D D) (E (J 141 D) D)) (E (J 167 D) D)) D) (E (J 297 D) D)) D) D)) D)) D) (E (J 45 (P D (E (J 4461 D) D))) (E (J 53 D) D))) (E (J 63 D) (E (J 81 D) D))) D)) (E (J 13 (P (P (P (P (P (P (P D D) D) (E (J 41 D) D)) D) (E (J 65 D) D)) (E (J 109 D) D)) D)) (E (J 13 (P (P (P D (E (J 73 D) D)) (E (J 129 D) D)) D)) (E (J 13 D) (E (J 13 D) (E (J 13 D) D)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk200 : (State.power 1 1 5 1 5).Closed :=
  checkCertificate_sound cert_chunk200 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk201 : Certificate := (P (P (P (P (P D D) (E (P (P (P D D) (E (P (P D D) D) D)) D) D)) (E (P (P (P (P D D) (E (P (P (P D (E (P D (E (P D D) D)) D)) D) D) D)) D) (E (P (P (P (P (P D (E (P D (E (J 37 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 55 D) D)) (E (J 61 D) D)) D) D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 53 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 103 D) D)) D)) D) D) (E (J 29 (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 1039 D) D))) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 265 D) D)) D)) D) D) (E (J 35 (P D (E (J 5663 D) D))) D)) D) (E (J 53 D) D)) D)) D) (E (P D D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk201 : (State.search 11 12 13 6).Closed :=
  checkCertificate_sound cert_chunk201 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk202 : Certificate := (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 33 D) D)) (E (J 37 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 43 D) D)) (E (J 47 D) D)) D) D) D)) D) (E (J 21 (P (P (P (P (P (P D D) (E (J 71 D) D)) (E (J 83 D) D)) D) D) (E (J 317 D) D))) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (P D (E (J 67 D) D)) D)) D) D) (E (J 25 (P (P (P (P D D) (E (J 173 D) D)) (E (J 277 D) D)) D)) D)) D) (E (J 33 (P D D)) D)) (E (J 43 D) (E (J 49 D) D))) D) (E (P (P D (E (J 55 D) D)) D) D))) (E (J 13 (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 671 D) D)) D)) D) D) (E (J 39 D) D)) D) (E (J 61 D) D)) (E (J 99 D) (E (J 147 D) D))) D)) (E (J 15 (P (P D (E (J 119 D) D)) (E (J 409 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk202 : (State.search 7 8 11 6).Closed :=
  checkCertificate_sound cert_chunk202 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk203 : Certificate := (P (P (P (P (P (P D (E (P (P D D) (E (P (P D (E (P D D) D)) D) D)) D)) D) (E (P (P (P (P D D) (E (P (P D (E (P (P D D) D) D)) D) D)) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (J 33 (P (P D (E (J 501 D) D)) D)) D)) D) D) D)) D) D)) D)) D) D)) (E (S (State.search 11 12 13 6) chunk201) (E (P D (E (P (P D (E (P D (E (J 93 D) D)) D)) D) D)) D))) D) (E (P (S (State.search 7 8 11 6) chunk202) D) (E (P (P (P (P (P D (E (P D (E (J 35 D) D)) D)) D) (E (J 15 (P (P D (E (J 89 D) D)) (E (J 191 D) D))) D)) (E (J 19 (P D D)) D)) D) (E (P (P D (E (J 19 D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk203 : (State.search 1 1 7 7).Closed :=
  checkCertificate_sound cert_chunk203 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible5 : Certificate := (P (S (State.search 1 1 7 5) chunk48) (E (J 7 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D (E (J 43 D) (E (J 45 D) D))) D) (E (P (P D (E (J 45 D) D)) D) D))) D) D) (E (P (P (P (P D D) (E (P (P (P D (E D D)) (E (J 45 D) D)) D) D)) D) D) D))) (S (State.power 5 6 29 1 3) chunk49)) D) D) (S (State.power 5 6 23 1 3) chunk52)) D) (S (State.power 5 6 19 1 3) chunk59)) (S (State.power 5 6 17 1 3) chunk69)) D) (E (J 31 (P (S (State.search 65 84 35 3) chunk77) D)) (E (S (State.search 845 1098 15 3) chunk81) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) D) (E (J 149 D) D)) D) D) (E (J 231 D) D)) D) (E (J 421 D) D)) (E (J 795 D) D)) D)) (E (J 37 D) D))))) (S (State.power 5 6 11 1 3) chunk95)) D)) (E (J 13 (P (S (State.search 25 31 17 4) chunk114) D)) (S (State.power 1 1 5 3 4) chunk124))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible5 : (State.search 1 1 5 5).Closed :=
  checkCertificate_sound cert_no_admissible5 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible6 : Certificate := (P (P (P (P (P (P D D) (S (State.power 1 1 13 1 5) chunk125)) (S (State.power 1 1 11 1 5) chunk136)) D) (E (P (P (S (State.search 7 8 13 5) chunk157) (S (State.power 7 8 11 1 4) chunk169)) D) (S (State.power 1 1 7 2 5) chunk175))) (S (State.power 1 1 5 1 5) chunk200))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible6 : (State.search 1 1 5 6).Closed :=
  checkCertificate_sound cert_no_admissible6 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible7 : Certificate := (P (S (State.search 1 1 7 7) chunk203) (E (J 7 (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 49 D) D)) D) D) (E (J 85 D) D)) D) D)) (E (J 19 (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 175 D) D)) D)) D)) D) (E (J 31 D) (E (J 37 D) D))) (E (J 53 D) (E (J 91 D) D))) D)) (E (J 13 (P (P (P D (E (J 45 D) D)) (E (J 63 D) D)) D)) (E (J 13 D) (E (J 13 D) (E (J 13 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible7 : (State.search 1 1 5 7).Closed :=
  checkCertificate_sound cert_no_admissible7 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible8 : Certificate := (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (J 13 (P D D)) D)) D) (E (P D D) D))) (E (J 7 (P (P (P D (E (J 31 D) D)) (E (J 53 D) D)) D)) (E (J 13 D) (E (J 13 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible8 : (State.search 1 1 5 8).Closed :=
  checkCertificate_sound cert_no_admissible8 _ (by decide +kernel)

end OddCofactor15
