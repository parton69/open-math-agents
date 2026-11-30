import OddValuation17.Certificate179

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1440 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 73 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 109 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 113 D) D)) D) D) (E (J 137 D) D)) (E (J 147 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 131 D) D)) (E (J 139 D) D)) D) (E (J 157 D) D)) D) D) (E (J 201 D) D)) (E (J 227 D) D)) D) D) (E (J 399 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1440 : (State.search 158627 202752 47 3).Closed :=
  checkCertificate_sound cert_chunk1440 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1441 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E D D)) D)) D) (E (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 123 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 131 D) D)) D) D) (E (J 161 D) D)) (E (J 177 D) D)) D) D) D)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) (E (J 111 D) D)) D) D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) (E (J 153 D) D)) (E (J 163 D) D)) D) (E (J 189 D) D)) D) D) (E (J 261 D) D)) (E (J 303 D) D)) D) D) (E (J 713 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1441 : (State.search 151249 193536 47 3).Closed :=
  checkCertificate_sound cert_chunk1441 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1442 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 73 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 115 D) D)) D) D) D)) D) D) D)) D) (E (P (S (State.search 158627 202752 47 3) chunk1440) D) D)) (E (P (P (S (State.search 151249 193536 47 3) chunk1441) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 161 D) D)) D) (E (J 179 D) D)) D) D) (E (J 219 D) D)) (E (J 239 D) D)) D) (E (J 299 D) D)) D) D) (E (J 527 D) D)) (E (J 741 D) D)) D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1442 : (State.search 3689 4608 41 4).Closed :=
  checkCertificate_sound cert_chunk1442 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1443 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 81 D) D)) D) D) D)) (E (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 119 D) D)) D) (E (J 133 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 181 D) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1443 : (State.search 136493 175104 57 3).Closed :=
  checkCertificate_sound cert_chunk1443 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1444 : Certificate := (P (P (P (P (P (P (P (S (State.search 136493 175104 57 3) chunk1443) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 125 D) D)) D) (E (J 137 D) D)) D) D) (E (J 159 D) D)) (E (J 169 D) D)) D) (E (J 197 D) D)) D) D) (E (J 275 D) D)) (E (J 325 D) D)) D) D) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 157 D) D)) D) D) (E (J 179 D) D)) D) (E (J 201 D) D)) D) D) (E (J 255 D) D)) (E (J 283 D) D)) D) (E (J 369 D) D)) D) D) (E (J 793 D) D)) (E (J 1399 D) D)) D)) D)) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) (E (J 169 D) D)) (E (J 173 D) D)) D) (E (J 187 D) D)) D) D) D) (E (J 227 D) D)) D) D) (E (J 277 D) D)) D) (E (J 333 D) D)) D) D) (E (J 505 D) D)) (E (J 625 D) D)) D) (E (J 1297 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1444 : (State.search 136493 175104 43 3).Closed :=
  checkCertificate_sound cert_chunk1444 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1445 : Certificate := (P (P (P (P (P (P (P D (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 75 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 75 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 117 D) D)) D) D) (E (J 141 D) D)) (E (J 153 D) D)) D) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1445 : (State.search 3451 4320 47 4).Closed :=
  checkCertificate_sound cert_chunk1445 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1446 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 79 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 117 D) D)) D) D) (E (J 141 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) (E (J 135 D) D)) D) (E (J 151 D) D)) D) D) (E (J 193 D) D)) (E (J 217 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1446 : (State.search 148393 190080 53 3).Closed :=
  checkCertificate_sound cert_chunk1446 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1447 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 95 D) D)) (E (J 97 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 135 D) D)) D) D) (E (J 169 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 119 D) D)) D) (E (J 129 D) D)) D) D) (E (J 149 D) D)) (E (J 157 D) D)) D) (E (J 181 D) D)) D) D) (E (J 247 D) D)) (E (J 285 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1447 : (State.search 141491 181440 53 3).Closed :=
  checkCertificate_sound cert_chunk1447 _ (by decide +kernel)

end OddValuation17
