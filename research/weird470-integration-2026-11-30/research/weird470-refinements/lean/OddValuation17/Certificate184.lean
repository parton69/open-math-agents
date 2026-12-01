import OddValuation17.Certificate183

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1472 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P D (E (J 75 D) D)) D)) D) (E (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 79 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 85 D) D)) D) D) (E (J 93 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 147 D) D)) D) D) (E (J 189 D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1472 : (State.search 3913 4928 53 4).Closed :=
  checkCertificate_sound cert_chunk1472 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1473 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 101 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 115 D) D)) D) D) (E (J 131 D) D)) (E (J 139 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 129 D) D)) D) (E (J 139 D) D)) D) D) (E (J 163 D) D)) (E (J 173 D) D)) D) (E (J 203 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 139 D) D)) D) (E (J 151 D) D)) D) D) (E (J 179 D) D)) (E (J 191 D) D)) D) (E (J 227 D) D)) D) D) (E (J 341 D) D)) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 187 D) D)) D) (E (J 211 D) D)) D) D) (E (J 269 D) D)) (E (J 301 D) D)) D) (E (J 401 D) D)) D) D) (E (J 955 D) D)) (E (J 1997 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1473 : (State.search 183911 236544 53 3).Closed :=
  checkCertificate_sound cert_chunk1473 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1474 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P D (E D D)) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 83 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 87 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 89 D) D)) D) D) D)) (E (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 103 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 135 D) D)) (E (J 143 D) D)) D) (E (J 161 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 127 D) D)) D) D) (E (J 145 D) D)) (E (J 155 D) D)) D) (E (J 177 D) D)) D) D) (E (J 239 D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1474 : (State.search 3731 4704 53 4).Closed :=
  checkCertificate_sound cert_chunk1474 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1475 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 137 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) (E (J 155 D) D)) (E (J 163 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 149 D) D)) D) (E (J 165 D) D)) D) D) (E (J 199 D) D)) (E (J 215 D) D)) D) (E (J 261 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 145 D) D)) D) D) (E (J 163 D) D)) D) (E (J 181 D) D)) D) D) (E (J 223 D) D)) (E (J 243 D) D)) D) (E (J 305 D) D)) D) D) (E (J 547 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1475 : (State.search 175357 225792 59 3).Closed :=
  checkCertificate_sound cert_chunk1475 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1476 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 119 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 143 D) D)) D) (E (J 155 D) D)) D) D) (E (J 185 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 161 D) D)) D) (E (J 179 D) D)) D) D) (E (J 221 D) D)) (E (J 241 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 181 D) D)) D) D) (E (J 211 D) D)) D) (E (J 243 D) D)) D) D) (E (J 323 D) D)) (E (J 369 D) D)) D) (E (J 531 D) D)) D) D) D)) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 201 D) D)) D) D) (E (J 239 D) D)) D) (E (J 279 D) D)) D) D) (E (J 393 D) D)) (E (J 461 D) D)) D) (E (J 749 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1476 : (State.search 160433 206976 59 3).Closed :=
  checkCertificate_sound cert_chunk1476 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1477 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (J 73 D) D)) D) D) D)) D)) D) D) D)) D) D) (E (P (P (S (State.search 4277 5376 53 4) chunk1471) D) D) D)) D) (E (P (P (P (P (S (State.search 3913 4928 53 4) chunk1472) D) D) (E (P (P (S (State.search 183911 236544 53 3) chunk1473) D) D) D)) D) D)) (E (P (P (P (P (P (S (State.search 3731 4704 53 4) chunk1474) D) D) (E (P (P (P (P (P (S (State.search 175357 225792 59 3) chunk1475) D) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 199 D) D)) D) D) (E (J 237 D) D)) D) (E (J 275 D) D)) D) D) (E (J 385 D) D)) (E (J 451 D) D)) D) (E (J 721 D) D)) D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (S (State.search 160433 206976 59 3) chunk1476) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 323 D) D)) D) D) (E (J 437 D) D)) D) (E (J 593 D) D)) D) D) (E (J 1519 D) D)) (E (J 3607 D) D))) D)) D) D) (E (J 83 (P (P (P (P (P (P (P (P D D) (E (J 607 D) D)) D) D) D) (E (J 1371 D) D)) D) D)) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1477 : (State.search 91 112 41 5).Closed :=
  checkCertificate_sound cert_chunk1477 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1478 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 91 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 95 D) D)) D) D) (E (J 105 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 119 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 95 D) D)) D) D) D)) (E (P (P (P (P D (E (J 99 D) D)) D) D) (E (J 111 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 119 D) D)) D) (E (J 129 D) D)) D) D) (E (J 149 D) D)) (E (J 157 D) D)) D) (E (J 181 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1478 : (State.search 3367 4256 59 4).Closed :=
  checkCertificate_sound cert_chunk1478 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1479 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 117 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 127 D) D)) D) (E (J 137 D) D)) D) D) (E (J 159 D) D)) (E (J 169 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) (E (J 207 D) D)) (E (J 225 D) D)) D) (E (J 277 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 169 D) D)) D) (E (J 189 D) D)) D) D) (E (J 233 D) D)) (E (J 257 D) D)) D) (E (J 327 D) D)) D) D) (E (J 619 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1479 : (State.search 178451 229824 59 3).Closed :=
  checkCertificate_sound cert_chunk1479 _ (by decide +kernel)

end OddValuation17
