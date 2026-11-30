import OddValuation17.Certificate145

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1168 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E D D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 147 D) D)) (E (J 149 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) (E (J 163 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 161 D) D)) (E (J 163 D) D)) D) D) D) D) (E (J 177 D) D)) (E (J 181 D) D)) D) D) (E (J 193 D) D)) D) (E (J 203 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 171 D) D)) (E (J 173 D) D)) D) D) D) D) (E (J 189 D) D)) (E (J 193 D) D)) D) D) (E (J 205 D) D)) D) (E (J 217 D) D)) D) D) D) D) D) D) (E (J 273 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1168 : (State.search 6695 8736 109 3).Closed :=
  checkCertificate_sound cert_chunk1168 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1169 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 143 D) D)) D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D (E (J 141 D) D)) (E (J 143 D) D)) D) D) (E (J 149 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 151 D) D)) D) D) D) D) (E (J 163 D) D)) (E (J 165 D) D)) D) D) (E (J 175 D) D)) D) (E (J 183 D) D)) D) D) D) D) D) D) D)) D) D)) (E (S (State.search 6955 9072 109 3) chunk1167) D)) D) (E (P (P (S (State.search 6695 8736 109 3) chunk1168) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 167 D) D)) D) D) (E (J 175 D) D)) (E (J 179 D) D)) D) D) D) D) (E (J 195 D) D)) (E (J 199 D) D)) D) D) (E (J 213 D) D)) D) (E (J 225 D) D)) D) D) D) D) D) D) (E (J 287 D) D)) D) (E (J 317 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1169 : (State.search 65 84 103 4).Closed :=
  checkCertificate_sound cert_chunk1169 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1170 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 143 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 157 D) D)) (E (J 159 D) D)) D) D) (E (J 167 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) D) D) (E (J 183 D) D)) (E (J 187 D) D)) D) D) (E (J 201 D) D)) D) (E (J 211 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 169 D) D)) D) D) (E (J 175 D) D)) (E (J 179 D) D)) D) D) D) D) (E (J 195 D) D)) (E (J 199 D) D)) D) D) (E (J 213 D) D)) D) (E (J 225 D) D)) D) D) D) D) D) D) (E (J 289 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1170 : (State.search 6565 8568 109 3).Closed :=
  checkCertificate_sound cert_chunk1170 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1171 : Certificate := (P (P (P (S (State.search 6565 8568 109 3) chunk1170) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 167 D) D)) D) D) (E (J 173 D) D)) D) D) (E (J 181 D) D)) (E (J 185 D) D)) D) D) D) D) (E (J 203 D) D)) (E (J 207 D) D)) D) D) (E (J 223 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) D) (E (J 303 D) D)) D) (E (J 337 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 173 D) D)) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) D) D) (E (J 195 D) D)) (E (J 197 D) D)) D) D) D) D) (E (J 219 D) D)) (E (J 223 D) D)) D) D) (E (J 241 D) D)) D) (E (J 257 D) D)) D) D) D) D) D) D) (E (J 341 D) D)) D) (E (J 383 D) D)) (E (J 411 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1171 : (State.search 6565 8568 103 3).Closed :=
  checkCertificate_sound cert_chunk1171 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1172 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D D) D) D) (E (J 153 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 161 D) D)) (E (J 163 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 155 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 179 D) D)) (E (J 181 D) D)) D) D) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) (E (J 217 D) D)) D) (E (J 229 D) D)) D) D) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1172 : (State.search 6305 8232 113 3).Closed :=
  checkCertificate_sound cert_chunk1172 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1173 : Certificate := (P (P (P (S (State.search 6305 8232 113 3) chunk1172) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 169 D) D)) D) (E (J 173 D) D)) D) D) (E (J 181 D) D)) D) D) (E (J 189 D) D)) (E (J 193 D) D)) D) D) D) D) (E (J 213 D) D)) (E (J 217 D) D)) D) D) (E (J 235 D) D)) D) (E (J 249 D) D)) D) D) D) D) D) D) (E (J 327 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 175 D) D)) D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 195 D) D)) (E (J 199 D) D)) D) D) D) D) (E (J 221 D) D)) (E (J 225 D) D)) D) D) (E (J 245 D) D)) D) (E (J 259 D) D)) D) D) D) D) D) D) (E (J 347 D) D)) D) (E (J 389 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1173 : (State.search 6305 8232 107 3).Closed :=
  checkCertificate_sound cert_chunk1173 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1174 : Certificate := (P (P (P (S (State.search 6305 8232 107 3) chunk1173) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 179 D) D)) D) D) (E (J 185 D) D)) D) (E (J 191 D) D)) D) D) (E (J 201 D) D)) D) D) (E (J 211 D) D)) (E (J 215 D) D)) D) D) D) D) (E (J 239 D) D)) (E (J 245 D) D)) D) D) (E (J 267 D) D)) D) (E (J 285 D) D)) D) D) D) D) D) D) (E (J 395 D) D)) D) (E (J 453 D) D)) (E (J 491 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) (E (J 199 D) D)) D) D) (E (J 209 D) D)) D) D) (E (J 219 D) D)) (E (J 223 D) D)) D) D) D) D) (E (J 251 D) D)) (E (J 257 D) D)) D) D) (E (J 283 D) D)) D) (E (J 303 D) D)) D) D) D) D) D) D) (E (J 429 D) D)) D) (E (J 497 D) D)) (E (J 543 D) D)) D) (E (J 675 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1174 : (State.search 6305 8232 101 3).Closed :=
  checkCertificate_sound cert_chunk1174 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1175 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (P (P (P (P (P (P (P D D) (E (J 157 D) D)) (E (J 161 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 161 D) D)) (E (J 163 D) D)) D) D) D) D) (E (J 177 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 169 D) D)) (E (J 173 D) D)) D) D) D) D) (E (J 187 D) D)) (E (J 191 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 169 D) D)) D) D) (E (J 177 D) D)) (E (J 179 D) D)) D) D) D) D) (E (J 197 D) D)) (E (J 201 D) D)) D) D) (E (J 215 D) D)) D) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1175 : (State.search 5785 7560 119 3).Closed :=
  checkCertificate_sound cert_chunk1175 _ (by decide +kernel)

end OddValuation17
