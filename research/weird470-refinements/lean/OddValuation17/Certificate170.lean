import OddValuation17.Certificate169

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1360 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 89 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 93 D) D)) D) (E (J 115 D) D)) (E (J 131 D) D)) D) D)) D) D) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) D) (E (J 127 D) D)) D) D) (E (J 181 D) D)) D) (E (J 279 D) D)) (E (J 405 D) D)) D)) (E (J 37 (P (P D (E (J 683 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1360 : (State.search 103037 129600 31 3).Closed :=
  checkCertificate_sound cert_chunk1360 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1361 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 71 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 71 (P D (E D D))) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 125 D) D)) D) D) (E (J 177 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D) (E (J 145 D) D)) D) D) (E (J 221 D) D)) D) (E (J 389 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1361 : (State.search 81719 103680 41 3).Closed :=
  checkCertificate_sound cert_chunk1361 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1362 : Certificate := (P (P (P (P (P (S (State.search 81719 103680 41 3) chunk1361) D) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) (E (J 149 D) D)) (E (J 161 D) D)) D) D) (E (J 233 D) D)) D) D) (E (J 515 D) D)) D) (E (J 619097 D) D))) (E (J 43 D) D))) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 131 D) D)) D) D) D) (E (J 147 D) D)) D) D) (E (J 169 D) D)) D) (E (J 187 D) D)) D) D) (E (J 231 D) D)) (E (J 255 D) D)) D) (E (J 323 D) D)) D) D) (E (J 605 D) D)) (E (J 905 D) D)) D)) (E (J 57 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1362 : (State.search 81719 103680 31 3).Closed :=
  checkCertificate_sound cert_chunk1362 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1363 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 61 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 65 D) D)) D) (E (J 75 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 103 D) D)) D) D)) D) D) (E (P (P D D) D) D))) (E (S (State.search 103037 129600 31 3) chunk1360) (E (P (P (P (P D (E (P D D) D)) D) D) (E (J 37 (P (P D (E (J 755 D) D)) D)) D)) D))) D) D) (E (P (P (P (S (State.search 81719 103680 31 3) chunk1362) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) D) D) D) (E (J 217 D) D)) D) D) (E (J 263 D) D)) D) (E (J 315 D) D)) D) D) (E (J 465 D) D)) (E (J 563 D) D)) D) (E (J 1061 D) D)) D) D)) (E (J 67 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 1311 D) D)) D)) D) (E (J 45 D) D)) D) D) (E (J 61 D) D)) (E (J 71 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1363 : (State.search 3553 4320 23 4).Closed :=
  checkCertificate_sound cert_chunk1363 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1364 : Certificate := (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P D (E (P D D) D)) D))) D) D) (S (State.power 187 216 23 1 4) chunk1359)) D) (E (P (S (State.search 3553 4320 23 4) chunk1363) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P D (E (J 93 D) D)) D)) D) (E (P (P (P (P D D) (E (J 121 D) D)) (E (J 141 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (P D (E (J 115 D) D)) D)) D) (E (P (P (P (P D D) (E (J 165 D) D)) (E (J 203 D) D)) D) D)) D) D) (E (J 41 (P (P (P (P D D) (E (J 345 D) D)) D) (E (J 1051 D) D))) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 335 D) D)) D) D)) (E (J 43 (P (P D (E (J 531 D) D)) D)) D)) D) (E (J 47 (P D D)) D)) D) D) (E (J 63 D) D)) (E (J 75 D) D)) D) D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1364 : (State.search 187 216 19 5).Closed :=
  checkCertificate_sound cert_chunk1364 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1365 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P (P D D) (E (J 99 D) D)) D)) D) (E (P (P (P (P D D) (E (J 131 D) D)) (E (J 155 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 125 D) D)) D)) D) (E (P (P (P (P (P D (E (J 135 D) D)) D) (E (J 185 D) D)) (E (J 233 D) D)) D) D)) D) D) (E (J 41 (P (P (P (P D D) (E (J 443 D) D)) D) (E (J 3159 D) D))) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 425 D) D)) D) D)) (E (J 43 (P (P (P D D) (E (J 803 D) D)) D)) D)) D) (E (J 49 (P D D)) D)) D) D) (E (J 67 D) D)) (E (J 79 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1365 : (State.search 60401 73680 23 4).Closed :=
  checkCertificate_sound cert_chunk1365 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1366 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 69 D) D)) D) D) (E (J 79 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 79 D) D)) D) D) (E (J 95 D) D)) D) D) (E (J 121 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 141 D) D)) D) (E (J 193 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D) (E (J 145 D) D)) D) D) (E (J 221 D) D)) D) (E (J 385 D) D)) (E (J 671 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1366 : (State.search 101959 129024 37 3).Closed :=
  checkCertificate_sound cert_chunk1366 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1367 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 65 D) D)) (E (J 67 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 97 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 165 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 201 D) D)) D) (E (J 331 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1367 : (State.search 95381 120960 41 3).Closed :=
  checkCertificate_sound cert_chunk1367 _ (by decide +kernel)

end OddValuation17
