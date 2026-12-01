import OddValuation17.Certificate168

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1352 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D (E (J 43 D) D)) D) D)) D) D) (E (P D D) D))) (E (P (P (P (P (P D D) (E (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 61 D) D)) (E (J 65 D) D)) D) (E (J 77 D) D)) D) D) (E (P (P (P (P D D) (E (J 85 D) D)) D) D) D))) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (J 85 D) D)) D) D) D)) D))) D) D) (E (P (P (S (State.search 96577 120960 29 3) chunk1351) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 89 D) D)) (E (J 99 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P D D) (E (J 165 D) D)) (E (J 203 D) D)) D) (E (J 427 D) D)) D)) D)) (E (J 35 (P (P (P (P (P (P D (E (J 171 D) D)) D) (E (J 259 D) D)) (E (J 363 D) D)) D) (E (J 5463 D) D))) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1352 : (State.search 4199 5040 23 4).Closed :=
  checkCertificate_sound cert_chunk1352 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1353 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D (E (J 49 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (P (P (P D (E (J 53 D) D)) (E (J 55 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 71 D) D)) (E (J 77 D) D)) D) (E (J 97 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 77 D) D)) D)) D) (E (P (P (P (P (P D (E (J 81 D) D)) D) (E (J 97 D) D)) (E (J 109 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) D) (E (J 191 D) D)) (E (J 245 D) D)) D) (E (J 659 D) D)) D)) D)) (E (J 37 (P (P (P (P (P (P (P D D) D) (E (J 201 D) D)) D) (E (J 329 D) D)) (E (J 517 D) D)) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1353 : (State.search 79781 96012 23 4).Closed :=
  checkCertificate_sound cert_chunk1353 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1354 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 49 D) D)) (E (J 51 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (P D (E (J 47 D) D)) D)) D) (E (P (P (P (P D D) (E (J 55 D) D)) (E (J 57 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 65 D) D)) D) (E (J 75 D) D)) (E (J 83 D) D)) D) (E (J 105 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 71 D) D)) D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 85 D) D)) D) (E (J 103 D) D)) (E (J 117 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P D D) D) (E (J 153 D) D)) D) (E (J 219 D) D)) (E (J 289 D) D)) D) (E (J 1131 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P D (E (J 149 D) D)) D) D) (E (J 229 D) D)) D) (E (J 415 D) D)) (E (J 769 D) D)) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1354 : (State.search 71383 85960 23 4).Closed :=
  checkCertificate_sound cert_chunk1354 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1355 : Certificate := (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P (P D D) D) (E (P D D) D))) (E (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 45 D) D)) D) D) (E (P (P D D) D) D))) (E (P (P D D) (E (P (P (P D (E (J 49 D) D)) D) D) D)) D))) D) D) (E (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (J 51 D) D)) D) D) D)) D)) D) D) D))) D) (E (P (S (State.search 4199 5040 23 4) chunk1352) D) (E (P (S (State.search 79781 96012 23 4) chunk1353) D) D))) (E (P (P (P (P (P (P D (E (P D (E D D)) D)) D) D) (E (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 47 D) D)) D) (E (J 55 D) D)) D) D) D)) D)) D) D) D)) D) (E (P (S (State.search 71383 85960 23 4) chunk1354) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1355 : (State.power 13 14 17 1 5).Closed :=
  checkCertificate_sound cert_chunk1355 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1356 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P (P D D) (E (J 47 D) D)) D)) D) (E (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) (E (J 57 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 55 D) D)) D) (E (J 61 D) D)) (E (J 67 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 101 D) D)) D) (E (J 137 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 77 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 83 D) D)) D) (E (J 99 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) D) (E (J 107 D) D)) D) (E (J 135 D) D)) (E (J 157 D) D)) D) D)) D) D) (E (J 37 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) D) D) (E (J 233 D) D)) D) (E (J 425 D) D)) (E (J 807 D) D)) D)) D)) (E (J 41 (P (P (P (P (P (P (P (P D D) D) (E (J 223 D) D)) D) D) (E (J 469 D) D)) D) (E (J 5201 D) D))) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1356 : (State.search 54587 65880 23 4).Closed :=
  checkCertificate_sound cert_chunk1356 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1357 : Certificate := (E (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E D D)) (E (P (P D D) (E (P (P D D) D) (E (P (P D D) D) D))) (E (P (P D D) (E (P (P D D) D) D)) D))) D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E (J 39 D) D)) D) D) D)) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E (J 39 D) D)) D) D) D)) D)) D) D) D)) D) D))) (S (State.power 13 14 17 1 5) chunk1355)) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (J 45 D) D)) D) D) D)) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P D (E (P (P D (E D D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 61 D) D)) D) D) D)) D)) D) D) D)) D) (E (P (S (State.search 54587 65880 23 4) chunk1356) D) D)) D)) D) (E (P (P D (E (P D (E (P D D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1357 : (State.power 1 1 13 1 6).Closed :=
  checkCertificate_sound cert_chunk1357 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1358 : Certificate := (E (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P D D) D)) D) D) (E (P D D) D))) (E (P (P (P (P (P D D) (E (P (P D (E (J 45 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 69 D) D)) D) D) (E (P (P (P D (E (J 73 D) D)) D) D) D))) (E (P (P D D) (E (P (P (P D (E (J 75 D) D)) D) D) D)) D))) D) D) (E (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P (P D (E (J 65 D) D)) D) (E (J 79 D) D)) D) D) D)) D)) D) D) D))) D) (E (P (P (P (P (P D (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P D (E (P (P D (E (J 51 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 69 D) D)) D) (E (J 83 D) D)) D) D) D)) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1358 : (State.power 11 12 19 1 5).Closed :=
  checkCertificate_sound cert_chunk1358 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1359 : Certificate := (E (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D (E (P D (E (J 45 D) D)) D)) D) (E (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) D)) D) D) (E (P D D) D))) (E (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 49 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 81 D) D)) (E (J 89 D) D)) D) (E (J 115 D) D)) D) D) (E (P (P (P D (E (J 131 D) D)) D) D) D))) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (J 133 D) D)) D) D) D)) D))) D) D) (E (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 147 D) D)) D) D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1359 : (State.power 187 216 23 1 4).Closed :=
  checkCertificate_sound cert_chunk1359 _ (by decide +kernel)

end OddValuation17
