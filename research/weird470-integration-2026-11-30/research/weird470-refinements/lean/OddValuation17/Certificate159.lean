import OddValuation17.Certificate158

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1272 : Certificate := (P (P (P (P (P (S (State.search 56975 73656 73 3) chunk1271) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 175 D) D)) D) D) (E (J 203 D) D)) D) (E (J 231 D) D)) D) D) (E (J 303 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 137 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) (E (J 155 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) D) D) D) (E (J 203 D) D)) D) D) (E (J 243 D) D)) D) (E (J 285 D) D)) D) D) (E (J 405 D) D)) (E (J 479 D) D)) D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1272 : (State.search 56975 73656 63 3).Closed :=
  checkCertificate_sound cert_chunk1272 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1273 : Certificate := (P (P (S (State.search 56975 73656 63 3) chunk1272) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 147 D) D)) D) D) D) D) D) D) (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 201 D) D)) (E (J 209 D) D)) D) (E (J 229 D) D)) D) D) D) (E (J 289 D) D)) D) D) (E (J 377 D) D)) D) (E (J 487 D) D)) D) D) (E (J 977 D) D)) (E (J 1557 D) D)) D)) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 159 D) D)) D) D) D) D) D) D) (E (J 189 D) D)) D) (E (J 201 D) D)) (E (J 209 D) D)) D) (E (J 225 D) D)) (E (J 235 D) D)) D) (E (J 261 D) D)) D) D) D) (E (J 343 D) D)) D) D) (E (J 475 D) D)) D) (E (J 665 D) D)) D) D) (E (J 2099 D) D)) (E (J 10451 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1273 : (State.search 56975 73656 59 3).Closed :=
  checkCertificate_sound cert_chunk1273 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1274 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 111 D) D)) D)) D) (E (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 119 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 133 D) D)) D) (E (J 141 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 159 D) D)) D) D) D) (E (J 185 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 149 D) D)) D) (E (J 159 D) D)) (E (J 163 D) D)) D) (E (J 175 D) D)) D) D) D) (E (J 209 D) D)) D) D) (E (J 251 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1274 : (State.search 50525 65472 79 3).Closed :=
  checkCertificate_sound cert_chunk1274 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1275 : Certificate := (P (P (P (P (S (State.search 50525 65472 79 3) chunk1274) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 177 D) D)) D) (E (J 189 D) D)) (E (J 197 D) D)) D) (E (J 213 D) D)) D) D) D) (E (J 267 D) D)) D) D) (E (J 339 D) D)) D) (E (J 427 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 149 D) D)) D) D) D) D) D) D) (E (J 173 D) D)) D) (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 233 D) D)) D) D) D) (E (J 297 D) D)) D) D) (E (J 389 D) D)) D) (E (J 509 D) D)) D) D) (E (J 1069 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1275 : (State.search 50525 65472 71 3).Closed :=
  checkCertificate_sound cert_chunk1275 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1276 : Certificate := (P (P (P (P (P (S (State.search 50525 65472 71 3) chunk1275) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) D) D) D) D) D) (E (J 203 D) D)) D) (E (J 217 D) D)) (E (J 227 D) D)) D) (E (J 247 D) D)) (E (J 259 D) D)) D) (E (J 289 D) D)) D) D) D) (E (J 393 D) D)) D) D) (E (J 575 D) D)) D) (E (J 881 D) D)) D) D) (E (J 9343 D) D))) D)) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 213 D) D)) D) (E (J 225 D) D)) D) D) D) D) D) D) (E (J 289 D) D)) D) (E (J 319 D) D)) (E (J 337 D) D)) D) (E (J 383 D) D)) (E (J 413 D) D)) D) (E (J 497 D) D)) D) D) D) (E (J 913 D) D)) D) D) (E (J 3435 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1276 : (State.search 50525 65472 61 3).Closed :=
  checkCertificate_sound cert_chunk1276 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1277 : Certificate := (P (P (P (P (P (P (P (P (P (P (S (State.search 1075 1364 67 4) chunk1267) D) D) (E (P (P (S (State.search 65575 84568 67 3) chunk1268) D) D) D)) (S (State.power 1075 1364 59 1 3) chunk1270)) D) D) (E (P (P (S (State.search 56975 73656 59 3) chunk1273) D) D) D)) D) D) (E (P (P (P (P (P (P (S (State.search 50525 65472 61 3) chunk1276) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 243 D) D)) D) (E (J 257 D) D)) D) D) D) D) D) D) (E (J 343 D) D)) D) (E (J 385 D) D)) (E (J 413 D) D)) D) (E (J 485 D) D)) (E (J 535 D) D)) D) (E (J 683 D) D)) D) D) D) (E (J 1827 D) D)) D) D)) D)) D) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 375 D) D)) (E (J 389 D) D)) D) D) (E (J 447 D) D)) D) (E (J 501 D) D)) D) D) D) D) D) D) (E (J 975 D) D)) D) (E (J 1421 D) D)) (E (J 1875 D) D)) D) (E (J 5755 D) D))) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1277 : (State.search 1075 1364 47 4).Closed :=
  checkCertificate_sound cert_chunk1277 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1278 : Certificate := (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P (P D (E D D)) D) D) (E (J 97 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 95 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 105 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) (E (J 141 D) D)) D) D) (E (J 165 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1278 : (State.search 1025 1302 67 4).Closed :=
  checkCertificate_sound cert_chunk1278 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1279 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 107 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 131 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 135 D) D)) D) D) (E (J 151 D) D)) D) (E (J 165 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 111 D) D)) D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) D) D) D) (E (J 141 D) D)) D) D) (E (J 159 D) D)) D) (E (J 177 D) D)) D) D) (E (J 215 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1279 : (State.search 62525 80724 71 3).Closed :=
  checkCertificate_sound cert_chunk1279 _ (by decide +kernel)

end OddValuation17
