import OddValuation17.Certificate157

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1264 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 113 D) D)) D) (E (J 123 D) D)) D) D) (E (J 139 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 125 D) D)) D) (E (J 137 D) D)) D) D) (E (J 159 D) D)) (E (J 169 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 153 D) D)) D) (E (J 169 D) D)) D) D) (E (J 205 D) D)) (E (J 223 D) D)) D) (E (J 275 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1264 : (State.search 69325 89280 61 3).Closed :=
  checkCertificate_sound cert_chunk1264 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1265 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 111 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 137 D) D)) D) (E (J 151 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 129 D) D)) D) D) (E (J 145 D) D)) D) (E (J 159 D) D)) D) D) (E (J 191 D) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1265 : (State.search 62275 80352 69 3).Closed :=
  checkCertificate_sound cert_chunk1265 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1266 : Certificate := (P (P (P (P (P (S (State.search 62275 80352 69 3) chunk1265) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 145 D) D)) D) D) (E (J 165 D) D)) D) (E (J 183 D) D)) D) D) (E (J 227 D) D)) (E (J 249 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 159 D) D)) D) D) D) (E (J 185 D) D)) D) D) (E (J 217 D) D)) D) (E (J 251 D) D)) D) D) (E (J 337 D) D)) (E (J 387 D) D)) D) (E (J 571 D) D)) D) D) D)) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 173 D) D)) D) D) D) (E (J 205 D) D)) D) D) (E (J 247 D) D)) D) (E (J 291 D) D)) D) D) (E (J 415 D) D)) (E (J 491 D) D)) D) (E (J 831 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1266 : (State.search 62275 80352 59 3).Closed :=
  checkCertificate_sound cert_chunk1266 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1267 : Certificate := (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D (E (J 87 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (P (P (P D D) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 139 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1267 : (State.search 1075 1364 67 4).Closed :=
  checkCertificate_sound cert_chunk1267 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1268 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 97 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 113 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) (E (J 139 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 175 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 135 D) D)) D) D) (E (J 153 D) D)) D) (E (J 169 D) D)) D) D) (E (J 203 D) D)) (E (J 221 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1268 : (State.search 65575 84568 67 3).Closed :=
  checkCertificate_sound cert_chunk1268 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1269 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 101 D) D)) D) D) D) (E (J 111 D) D)) D) D) (E (J 121 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 111 D) D)) D) D) D) (E (J 125 D) D)) D) D) (E (J 139 D) D)) D) (E (J 151 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 161 D) D)) D) D) (E (J 193 D) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1269 : (State.search 63425 81840 69 3).Closed :=
  checkCertificate_sound cert_chunk1269 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1270 : Certificate := (E (P (P (P (P (S (State.search 63425 81840 69 3) chunk1269) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 147 D) D)) D) D) (E (J 167 D) D)) D) (E (J 185 D) D)) D) D) (E (J 229 D) D)) (E (J 251 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 159 D) D)) D) D) D) (E (J 187 D) D)) D) D) (E (J 219 D) D)) D) (E (J 253 D) D)) D) D) (E (J 343 D) D)) (E (J 395 D) D)) D) (E (J 589 D) D)) D) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1270 : (State.power 1075 1364 59 1 3).Closed :=
  checkCertificate_sound cert_chunk1270 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1271 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 129 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) D) D) D) (E (J 163 D) D)) D) D) (E (J 187 D) D)) D) (E (J 213 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1271 : (State.search 56975 73656 73 3).Closed :=
  checkCertificate_sound cert_chunk1271 _ (by decide +kernel)

end OddValuation17
