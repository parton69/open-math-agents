import OddValuation17.Certificate041

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk336 : Certificate := (P (P (P (P (P (P (S (State.search 21025 27001 59 3) chunk335) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 145 D) D)) D) (E (J 159 D) D)) D) D) (E (J 191 D) D)) (E (J 207 D) D)) D) (E (J 249 D) D)) D) D) (E (J 389 D) D)) (E (J 495 D) D)) D) D) D)) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 131 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) (E (J 223 D) D)) D) (E (J 257 D) D)) D) D) (E (J 349 D) D)) (E (J 403 D) D)) D) (E (J 605 D) D)) D) D) (E (J 4843 D) D))) (E (J 61 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk336 : (State.search 21025 27001 47 3).Closed :=
  checkCertificate_sound cert_chunk336 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk337 : Certificate := (P (P (P (S (State.search 21025 27001 47 3) chunk336) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) D) D) D) D) D) D) (E (J 175 D) D)) D) (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 233 D) D)) D) D) D) (E (J 297 D) D)) D) D) (E (J 391 D) D)) D) (E (J 511 D) D)) D) D) (E (J 1081 D) D)) (E (J 1835 D) D)) D)) (E (J 69 D) D))) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 159 D) D)) (E (J 163 D) D)) D) D) (E (J 171 D) D)) D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 217 D) D)) D) (E (J 233 D) D)) (E (J 243 D) D)) D) (E (J 265 D) D)) (E (J 279 D) D)) D) (E (J 315 D) D)) D) D) D) (E (J 445 D) D)) D) D) (E (J 691 D) D)) D) (E (J 1185 D) D)) D) D)) (E (J 77 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk337 : (State.search 21025 27001 41 3).Closed :=
  checkCertificate_sound cert_chunk337 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk338 : Certificate := (P (P (P (P (P (S (State.search 21025 27001 41 3) chunk337) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 187 D) D)) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 205 D) D)) D) (E (J 211 D) D)) D) D) (E (J 221 D) D)) D) D) (E (J 235 D) D)) (E (J 239 D) D)) D) D) D) D) (E (J 271 D) D)) (E (J 279 D) D)) D) D) (E (J 307 D) D)) D) (E (J 331 D) D)) D) D) D) D) D) D) (E (J 489 D) D)) D) (E (J 581 D) D)) (E (J 645 D) D)) D) (E (J 839 D) D)) (E (J 999 D) D)) D) (E (J 1679 D) D)) D) D)) (E (J 97 D) D))) D) D) (E (J 171 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 771 D) D)) D) D) D) D) D) (E (J 957 D) D)) D) D) D) D) D) (E (J 1317 D) D)) (E (J 1411 D) D)) D) (E (J 1655 D) D)) (E (J 1819 D) D)) D) D) D) D) (E (J 3815 D) D)) (E (J 4983 D) D)) D) D) (E (J 125303 D) D))) (E (J 209 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk338 : (State.search 21025 27001 31 3).Closed :=
  checkCertificate_sound cert_chunk338 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk339 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) (E (P (P D (E D D)) D) D))) D) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 109 D) (E (J 109 D) D))) (E (J 111 D) (E (J 111 (P D (E D D))) D))) D) (E (J 117 D) (E (J 117 D) D))) D) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) D) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) (E (J 113 D) D))) (E (J 115 D) (E (J 115 D) D))) D) (E (J 119 D) (E (J 121 D) D))) (E (J 121 D) (E (J 123 D) D))) D) (E (J 129 D) (E (J 129 D) D))) D) D) D) (E (J 145 D) (E (J 147 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 131 D) D)) D) D) D) (E (J 149 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk339 : (State.search 575 744 83 3).Closed :=
  checkCertificate_sound cert_chunk339 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk340 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) (E (J 133 D) D))) D) (E (J 137 D) (E (J 139 D) D))) (E (J 141 D) (E (J 143 D) D))) D) (E (J 147 D) (E (J 149 D) D))) (E (J 153 D) (E (J 155 D) D))) D) (E (J 163 D) (E (J 165 D) D))) D) D) D) (E (J 191 D) (E (J 195 D) D))) D) D) (E (J 225 D) (E (J 233 D) D))) D) (E (J 261 D) (E (J 273 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 151 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) (E (J 197 D) D)) D) D) (E (J 235 D) D)) D) (E (J 275 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk340 : (State.power 575 744 73 1 2).Closed :=
  checkCertificate_sound cert_chunk340 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk341 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) (E (J 139 D) D))) D) (E (J 145 D) (E (J 147 D) D))) (E (J 149 D) (E (J 151 D) D))) D) (E (J 157 D) (E (J 159 D) D))) (E (J 161 D) (E (J 165 D) D))) D) (E (J 173 D) (E (J 177 D) D))) D) D) D) (E (J 205 D) (E (J 211 D) D))) D) D) (E (J 247 D) (E (J 255 D) D))) D) (E (J 289 D) (E (J 303 D) D))) D) D) (E (J 413 D) (E (J 447 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 161 D) D)) (E (J 167 D) D)) D) (E (J 179 D) D)) D) D) D) (E (J 215 D) D)) D) D) (E (J 259 D) D)) D) (E (J 307 D) D)) D) D) (E (J 449 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk341 : (State.power 575 744 71 1 2).Closed :=
  checkCertificate_sound cert_chunk341 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk342 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 157 D) (E (J 159 D) D))) D) (E (J 165 D) (E (J 167 D) D))) (E (J 169 D) (E (J 171 D) D))) D) (E (J 181 D) (E (J 183 D) D))) (E (J 187 D) (E (J 191 D) D))) D) (E (J 201 D) (E (J 207 D) D))) D) D) D) (E (J 249 D) (E (J 257 D) D))) D) D) (E (J 311 D) (E (J 325 D) D))) D) (E (J 381 D) (E (J 407 D) D))) D) D) (E (J 629 D) (E (J 711 D) D))) (E (J 827 D) (E (J 985 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) (E (J 139 D) D)) D) D) D) D) D) D) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 175 D) D)) D) (E (J 187 D) D)) (E (J 195 D) D)) D) (E (J 211 D) D)) D) D) D) (E (J 263 D) D)) D) D) (E (J 333 D) D)) D) (E (J 417 D) D)) D) D) (E (J 729 D) D)) (E (J 1009 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk342 : (State.power 575 744 67 1 2).Closed :=
  checkCertificate_sound cert_chunk342 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk343 : Certificate := (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) (E (J 163 D) D)) D) (E (J 169 D) D)) D) D) D) D) D) D) (E (J 201 D) (E (J 205 D) D))) D) (E (J 217 D) (E (J 221 D) D))) (E (J 225 D) (E (J 229 D) D))) D) (E (J 245 D) (E (J 249 D) D))) (E (J 257 D) (E (J 263 D) D))) D) (E (J 285 D) (E (J 295 D) D))) D) D) D) (E (J 387 D) (E (J 407 D) D))) D) D) (E (J 563 D) (E (J 613 D) D))) D) (E (J 853 D) (E (J 987 D) D))) D) D) (E (J 6901 D) D))) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 157 D) D)) (E (J 161 D) D)) D) D) (E (J 169 D) D)) D) (E (J 177 D) D)) D) D) D) D) D) D) (E (J 213 D) D)) D) (E (J 229 D) D)) (E (J 239 D) D)) D) (E (J 261 D) D)) (E (J 275 D) D)) D) (E (J 309 D) D)) D) D) D) (E (J 431 D) D)) D) D) (E (J 661 D) D)) D) (E (J 1101 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk343 : (State.power 575 744 61 1 2).Closed :=
  checkCertificate_sound cert_chunk343 _ (by decide +kernel)

end OddValuation17
