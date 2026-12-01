import OddValuation17.Certificate170

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1368 : Certificate := (P (P (P (P (P (S (State.search 95381 120960 41 3) chunk1367) D) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 419 D) D)) D) (E (J 2253 D) D))) D)) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) (E (J 211 D) D)) (E (J 229 D) D)) D) (E (J 283 D) D)) D) D) (E (J 477 D) D)) (E (J 647 D) D)) D) D)) (E (J 57 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1368 : (State.search 95381 120960 31 3).Closed :=
  checkCertificate_sound cert_chunk1368 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1369 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P D D) D)) D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E (J 57 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 81 D) D)) D) (E (J 97 D) D)) D)) D) D)) D) D) (E (P (P (S (State.search 101959 129024 37 3) chunk1366) D) D) (E (P (P (P D (E (J 39 D) D)) D) D) D))) (E (S (State.search 95381 120960 31 3) chunk1368) (E (P (P (P (P D (E (J 43 D) D)) D) D) (E (J 57 D) D)) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 41 (P D (E (J 1271 D) D))) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1369 : (State.power 143 168 23 1 4).Closed :=
  checkCertificate_sound cert_chunk1369 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1370 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D (E (P D (E (J 47 D) D)) D)) D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D (E D D)) D) (E (J 53 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 59 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) (E (J 71 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 89 D) D)) (E (J 99 D) D)) D) D)) D) D) (E (P D D) D))) (E (P D (E (P (P D D) D) D)) D))) D) D) (S (State.power 143 168 23 1 4) chunk1369))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1370 : (State.search 143 168 23 5).Closed :=
  checkCertificate_sound cert_chunk1370 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1371 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 69 D) D)) D) D) (E (J 79 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 139 D) D)) D) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1371 : (State.search 2717 3360 39 4).Closed :=
  checkCertificate_sound cert_chunk1371 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1372 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 63 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 113 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D) (E (J 145 D) D)) D) D) (E (J 219 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 289 D) D)) D) (E (J 659 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1372 : (State.search 100529 127680 41 3).Closed :=
  checkCertificate_sound cert_chunk1372 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1373 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 131 D) D)) D) D) (E (J 161 D) D)) (E (J 177 D) D)) D) D) (E (J 265 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1373 : (State.search 84227 107520 47 3).Closed :=
  checkCertificate_sound cert_chunk1373 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1374 : Certificate := (P (P (P (P (P (S (State.search 84227 107520 47 3) chunk1373) D) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 153 D) D)) D) (E (J 175 D) D)) D) D) (E (J 233 D) D)) (E (J 269 D) D)) D) D) (E (J 543 D) D)) D) D)) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 217 D) D)) D) D) (E (J 315 D) D)) (E (J 381 D) D)) D) D) (E (J 1367 D) D)) D)) D)) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) D) D) D) (E (J 175 D) D)) D) D) (E (J 205 D) D)) D) (E (J 233 D) D)) D) D) (E (J 307 D) D)) (E (J 349 D) D)) D) (E (J 491 D) D)) D) D) (E (J 1689 D) D)) (E (J 22039 D) D))) (E (J 61 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1374 : (State.search 84227 107520 37 3).Closed :=
  checkCertificate_sound cert_chunk1374 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1375 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 119 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) (E (J 169 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 119 D) D)) D) (E (J 129 D) D)) D) D) (E (J 149 D) D)) (E (J 157 D) D)) D) (E (J 181 D) D)) D) D) (E (J 247 D) D)) (E (J 285 D) D)) D) D) (E (J 615 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1375 : (State.search 78793 100800 47 3).Closed :=
  checkCertificate_sound cert_chunk1375 _ (by decide +kernel)

end OddValuation17
